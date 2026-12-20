"""Plot the planar counterexample in Proof.lean. Run with MPLBACKEND=Agg.

All Euclidean coordinates are in Q(sqrt(3)). The circles share a rational
parametrization of the unit circle. Each is stored as its exact translation
and dilation of that one mesh. Only the rendering stage uses floats.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from hashlib import sha256
import json
import math
from pathlib import Path

import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Polygon, Rectangle
import numpy as np

OUT = Path(__file__).resolve().parent
INK, BLUE, TEAL, RED, AMBER = "#1e293b", "#2563eb", "#0d9488", "#dc2626", "#d97706"
GRID = "#e2e8f0"
COLORS = (BLUE, TEAL, AMBER)
mpl.rcParams.update({
    "font.family": "DejaVu Serif", "font.size": 10, "mathtext.fontset": "dejavuserif",
    "text.color": INK, "axes.labelcolor": INK, "axes.titlecolor": INK,
    "axes.titlesize": 10.5, "xtick.color": INK, "ytick.color": INK,
    "xtick.labelsize": 9.5, "ytick.labelsize": 9.5, "pdf.fonttype": 42,
    "path.simplify": False, "lines.solid_capstyle": "round",
    "savefig.facecolor": "white", "figure.dpi": 120, "hatch.linewidth": .55,
})


@dataclass(frozen=True)
class Q:
    a: F = F(0)
    b: F = F(0)

    def __add__(x, y):
        return Q(x.a+y.a, x.b+y.b)

    def __sub__(x, y):
        return Q(x.a-y.a, x.b-y.b)

    def __mul__(x, y):
        return Q(x.a*y.a + 3*x.b*y.b, x.a*y.b + x.b*y.a)

    def __truediv__(x, y):
        d = y.a*y.a - 3*y.b*y.b
        return x * Q(y.a/d, -y.b/d)

    def nonnegative(x):
        if x.b == 0:
            return x.a >= 0
        if x.b > 0:
            return x.a >= 0 or 3*x.b*x.b > x.a*x.a
        return x.a >= 0 and x.a*x.a > 3*x.b*x.b

    def encode(x):
        return [str(x.a), str(x.b)]


def point(v):
    return [t.encode() for t in v]


def add(u, v):
    return tuple(a+b for a, b in zip(u, v))


def sub(u, v):
    return tuple(a-b for a, b in zip(u, v))


def scale(c, v):
    return tuple(c*a for a in v)


def dot(u, v):
    return sum((a*b for a, b in zip(u, v)), Q())


ZERO, ONE, ROOT = Q(), Q(F(1)), Q(b=F(1))
ORIGIN = (ZERO, ZERO)
P, MU, EPS = 2, F(1), F(5)  # explicit_risk_gap


def class_means():
    # classMean in dimension two, by successive rotations through 2*pi/3.
    c, s = Q(F(-1, 2)), ROOT*Q(F(1, 2))
    x, y = Q(MU), ZERO
    for _ in range(3):
        yield x, y
        x, y = c*x-s*y, s*x+c*y


MEANS = tuple(class_means())
SIDE = ROOT*Q(MU)


def cells(extent, eps):
    """Clip the viewport against the two shifted bisectors for each label.

    The worst perturbation along m_k-m_j costs eps * ||m_k-m_j||.
    Closures give the fill. The boundary records implement the Lean tie rule.
    """
    lo, hi = Q(-extent), Q(extent)
    result = []
    for k, m in enumerate(MEANS):
        poly = [(lo, lo), (hi, lo), (hi, hi), (lo, hi)]
        normals = {j: sub(m, n) for j, n in enumerate(MEANS) if k != j}
        cut = SIDE * Q(eps)
        for normal in normals.values():
            clipped = []
            for u, v in zip(poly, poly[1:]+poly[:1]):
                a, b = dot(u, normal)-cut, dot(v, normal)-cut
                if a.nonnegative():
                    clipped.append(u)
                if a.nonnegative() != b.nonnegative() and a != ZERO and b != ZERO:
                    clipped.append(sub(u, scale(a/(a-b), sub(u, v))))
            poly = clipped
        edges = []
        for j, normal in normals.items():
            ends = [i for i, v in enumerate(poly) if dot(v, normal) == cut]
            edges.append({"against": j, "indices": ends, "included": k < j})
        apex, = set(edges[0]["indices"]) & set(edges[1]["indices"])
        result.append({"k": k, "polygon": [point(v) for v in poly], "edges": edges,
                       "apex": apex, "apex_included": all(e["included"] for e in edges)})
    tick = 4 if eps else 1
    return {"budget": str(eps), "extent": str(extent), "ticks": [i*tick for i in range(-2, 3)],
            "cells": result}


def unit_circle(n):
    """Exact knots on S^1 via stereographic projection and quarter turns."""
    knots = []
    for quadrant in range(4):
        for j in range(n):
            t = F(j, n)
            x, y = (1-t*t)/(1+t*t), 2*t/(1+t*t)
            for _ in range(quadrant):
                x, y = -y, x
            knots.append([str(x), str(y)])
    return {"per_quadrant": n, "knots": knots}


def clearance():
    # On the V0,V1 bisector choose distance 7, so both offsets are visible.
    # The two supporting lines are normal to m0-m1. One excludes its edge.
    normal = scale(ONE/SIDE, sub(MEANS[0], MEANS[1]))
    middle = scale(Q(F(7)/MU), add(MEANS[0], MEANS[1]))
    offset = scale(Q(EPS), normal)
    return {"labels": [0, 1], "midpoint": point(middle),
            "ends": [point(add(middle, offset)), point(sub(middle, offset))],
            "length": str(2*EPS)}


def dataset():
    p, mu, eps = P, MU, EPS
    # The adversary reaches a wrong vertex of norm mu from this open disk.
    r = eps - mu
    threshold = r*r
    covariance = [[int(i == j) for j in range(p)] for i in range(p)]
    moment = sum(covariance[i][i] for i in range(p)) + mu*mu
    tail = moment/threshold
    lower = 1-tail
    constant_label = 0
    errors = [int(k != constant_label) for k in range(len(MEANS))]
    prior = [F(1, len(MEANS))]*len(MEANS)
    const = sum(w*e for w, e in zip(prior, errors))
    divisions = math.lcm(lower.denominator, const.denominator)
    wrong = [1, 0, 0]
    k = 1
    x_scale = (r-mu)/mu
    x, y = scale(Q(x_scale), MEANS[k]), MEANS[wrong[k]]
    delta = sub(y, x)
    norm_sq = dot(delta, delta)
    if norm_sq.b:
        raise ValueError("This example requires a rational squared length")
    return {
        "coordinate_encoding": "Point [[a,b],[c,d]] means (a+b*sqrt(3), c+d*sqrt(3)).",
        "model": {"p": p, "mu": str(mu), "epsilon": str(eps), "prior": list(map(str, prior)),
                  "covariance": covariance, "means": list(map(point, MEANS)),
                  "triangle": [[0, 1], [1, 2], [2, 0]]},
        "unit_circle": unit_circle(128),
        "fig1": {
            "voronoi": cells(F(12, 5), F(0)), "safe": cells(F(10), eps),
            "clearance": clearance(),
            "contours": [{"k": i, "center": point(m), "radius": str(s),
                          "log_peak_over_density": str(s*s/2)}
                         for i, m in enumerate(MEANS) for s in (F(1, 2), F(1))],
        },
        "proof_disk": {"center": point(ORIGIN), "radius": str(r), "closed": False},
        "fig2": {
            "wrong_vertex": wrong, "true_label": k, "x": point(x), "y": point(y),
            "x_scale": str(x_scale), "delta": point(delta), "delta_sq": str(norm_sq.a),
            "reach_disk": {"center": point(y), "radius": str(eps), "closed": True},
            "tangent": point(scale(Q(-r/mu), y)),
            "moment": str(moment), "tail_threshold": str(threshold), "tail_upper": str(tail),
            "nearest_lower_by_class": [str(lower)]*3, "constant_label": constant_label,
            "constant_errors": errors, "nearest_interval": [str(lower), "1"],
            "constant_risk": str(const), "gap_interval": [str(const), str(lower)],
            "gap": str(lower-const),
            "risk_ticks": [str(F(j, divisions)) for j in range(divisions+1)],
        },
    }


def xy(p):
    return np.array([float(F(a))+math.sqrt(3)*float(F(b)) for a, b in p])


def circle(ax, data, spec, **style):
    center = tuple(Q(F(a), F(b)) for a, b in spec["center"])
    radius = F(spec["radius"])
    def sample(pair):
        u = tuple(Q(F(s)*radius) for s in pair)
        return xy(point(add(center, u)))
    vertices = [sample(knot) for knot in data["unit_circle"]["knots"]]
    ax.add_patch(Polygon(vertices, closed=True, **style))


def label(ax, x, y, s, *, offset=(0, 0), ha="center", **kwargs):
    return ax.annotate(s, (x, y), xytext=offset, textcoords="offset points",
                       ha=ha, va="center", zorder=9, **kwargs)


def heading(ax, n, title):
    ax.set_title(r"$\mathrm{(" + n + r")}$  " + title, pad=8, fontweight="semibold")


DASH = (0, (3.3, 2.3))


def edge_key(ax):
    keys = [Line2D([], [], lw=1.05, color=INK, ls=ls, marker="o", ms=4, mfc=fc)
            for ls, fc in [("-", INK), (DASH, "white")]]
    ax.legend(keys, ["included", "excluded"], loc="center", frameon=False,
              bbox_to_anchor=(.5, -.164), ncol=2, handletextpad=.55, columnspacing=1.4,
              handlelength=2.1, borderaxespad=0, borderpad=0, fontsize=9.5)


def plane(ax, data, key):
    panel = data["fig1"][key]
    safe = key == "safe"
    L = float(F(panel["extent"]))
    ax.set(xlim=(-L, L), ylim=(-L, L), aspect="equal",
           xticks=panel["ticks"], yticks=panel["ticks"])
    ax.tick_params(length=0, pad=4)
    ax.set_axisbelow(True)
    ax.grid(color=GRID, linewidth=.55)
    for spine in ax.spines.values():
        spine.set_color(INK)
        spine.set_alpha(.35)
        spine.set_linewidth(.55)
    means = np.array([xy(v) for v in data["model"]["means"]])
    for cell in panel["cells"]:
        k = cell["k"]
        color = COLORS[k]
        vertices = np.array([xy(v) for v in cell["polygon"]])
        ax.add_patch(Polygon(vertices, fc=color, ec="none", alpha=.15 if safe else .06))
        for edge in cell["edges"]:
            if not safe and not edge["included"]:
                continue   # shared ray in the ordinary diagram
            ax.plot(*vertices[edge["indices"]].T, color=color if safe else INK,
                    lw=1.18 if safe else .93, alpha=1 if safe else .86,
                    ls="-" if edge["included"] else DASH, zorder=4)
        if safe:
            ax.plot(*vertices[cell["apex"]], "o", ms=4.0, mec=color, mew=1,
                    mfc=color if cell["apex_included"] else "white", zorder=5)
        name = "S" if safe else "V"
        anchor = ((8.7, 1.45), (-5.55, 6.75), (-5.55, -6.75)) if safe else (
            (1.75, 1.32), (-1.64, 1.59), (-1.64, -1.59))
        label(ax, *anchor[k], rf"${name}_{k}$", color=color, fontsize=10.5)
    if safe:
        disk = data["proof_disk"]
        circle(ax, data, disk, fc=mpl.colors.to_rgba(RED, .075), ec=RED,
               lw=1.1, ls=DASH, zorder=2)
        label(ax, 0, -2.28, rf"$\Vert x\Vert <{disk['radius']}$", color=RED)
        gap = data["fig1"]["clearance"]
        a, b = map(xy, gap["ends"])
        ax.annotate("", xy=a, xytext=b, arrowprops=dict(
            arrowstyle="<->", color=INK, lw=.85, mutation_scale=10, shrinkA=1, shrinkB=1))
        label(ax, *xy(gap["midpoint"]), rf"$2\varepsilon={gap['length']}$",
              offset=(5, 9), rotation=-30, fontsize=9.5)
        edge_key(ax)
    else:
        contours = data["fig1"]["contours"]
        for c in sorted(contours, key=lambda c: -F(c["radius"])):
            color = COLORS[c["k"]]
            inner = c["radius"] == "1/2"
            circle(ax, data, c, fc=mpl.colors.to_rgba(color, .105 if inner else .045),
                   ec=mpl.colors.to_rgba(color, 1 if inner else .8), lw=.86, zorder=2)
        radii = r",\, ".join(c["radius"] for c in contours if c["k"] == 0)
        ax.text(.5, -.164, rf"Density contours at $r={radii}$", transform=ax.transAxes,
                ha="center", va="center", fontsize=9.5)
    for i, j in data["model"]["triangle"]:
        ax.plot(*means[[i, j]].T, color=INK, lw=.85, zorder=5)
    for i, m in enumerate(means):
        ax.plot(*m, "o", mfc=COLORS[i], mec="white", mew=.9 if not safe else .55,
                ms=6.4 if not safe else 4, zorder=6)
        if not safe:
            label(ax, *m, rf"$m_{i}$", offset=[(0, 11), (0, 11), (0, -11)][i])


def figure_one(data):
    fig, axes = plt.subplots(1, 2, figsize=(6.98, 3.58))
    fig.subplots_adjust(left=.045, right=1, bottom=.162, top=.915, wspace=.16)
    plane(axes[0], data, "voronoi")
    plane(axes[1], data, "safe")
    heading(axes[0], "a", rf"Nearest-mean cells, $\mu={data['model']['mu']}$")
    heading(axes[1], "b", rf"Safe regions, $\varepsilon={data['model']['epsilon']}$")
    return fig


def attack(ax, data):
    w = data["fig2"]
    disk, reach = data["proof_disk"], w["reach_disk"]
    x, y = xy(w["x"]), xy(w["y"])
    r, eps = int(disk["radius"]), int(reach["radius"])
    ax.set(xlim=(y[0]-eps-.22, y[0]+eps+.22), ylim=(-eps-.22, eps+.22), aspect="equal")
    ax.axis("off")
    circle(ax, data, reach, fc=mpl.colors.to_rgba(BLUE, .09), ec=BLUE, lw=1.25)
    # Composite the same red as in (1b) onto white, covering the blue fill.
    fill = .075*np.array(mpl.colors.to_rgb(RED)) + .925
    circle(ax, data, disk, fc=fill, ec=RED, lw=1.1, ls=DASH)
    ax.plot(*xy(w["tangent"]), "o", ms=3.8, color=INK, zorder=4)
    ax.plot(*xy(disk["center"]), "+", ms=5, color=INK, mew=.9)
    label(ax, 0, 0, "$0$", offset=(-5, -8))
    ax.annotate("", xy=y, xytext=x, arrowprops=dict(arrowstyle="-|>", lw=1.3, color=INK,
                mutation_scale=12, shrinkA=2, shrinkB=3.4), zorder=5)
    k = w["true_label"]
    j = w["wrong_vertex"][k]
    for p, i in ((x, k), (y, j)):
        ax.plot(*p, "o", ms=6.8, mfc=COLORS[i], mec="white", mew=.9, zorder=6)
    label(ax, *x, rf"$x={w['x_scale']}m_{k}$", offset=(6, 4), ha="left")
    label(ax, *y, rf"$y=m_{j}$", offset=(6, -5), ha="left")
    label(ax, *(x+y)/2, r"$\delta=y-x$", ha="left", offset=(7, 7))
    label(ax, 0, -2.30, rf"$\Vert x\Vert <{r}$", color=RED, fontsize=10.5)
    label(ax, eps, 0, rf"$\overline{{B}}_{eps}(y)$", color=BLUE)
    heading(ax, "a", f"An attack on class {k}")
    ax.text(.5, -.065, rf"$\Vert\delta\Vert=\sqrt{{{w['delta_sq']}}}<{eps}$",
            ha="center", va="center", transform=ax.transAxes)


def comparison(ax, data):
    w = data["fig2"]
    a, b = map(F, w["gap_interval"])
    ax.set(xlim=(-.025, 1.025), ylim=(0, 1))
    ax.axis("off")
    heading(ax, "b", rf"Robust risk at $\varepsilon={data['model']['epsilon']}$")
    label(ax, .5, .908, rf"$\mathbb{{E}}_k\Vert X\Vert ^2={data['model']['p']}"
          rf"+\Vert m_k\Vert ^2={w['moment']}$", fontsize=10.5)
    label(ax, .5, .762, rf"$\mathbb{{P}}_k(\Vert X\Vert \geq {data['proof_disk']['radius']})"
          rf"\leq\dfrac{{{w['moment']}}}{{{w['tail_threshold']}}}$", fontsize=10.5)
    h = .085
    top, bottom = .502, .16
    ticks = list(map(F, w["risk_ticks"]))
    lo, hi = ticks[0], ticks[-1]
    for risk, row, name, op, color in (
            (F(w["nearest_interval"][0]), top, "Nearest mean", r"\geq", RED),
            (F(w["constant_risk"]), bottom, f"Constant {w['constant_label']}", "=", BLUE)):
        label(ax, float(lo), row+.103, name, ha="left")
        label(ax, float(hi), row+.103, rf"${op} {risk}$", color=color, ha="right", fontsize=10.5)
        ax.add_patch(Rectangle((float(lo), row-h/2), float(risk-lo), h, fc=color, lw=0))
        # The hatched extension is the part above the certified lower bound.
        style = dict(fc="white", ec=mpl.colors.to_rgba(RED, .52), hatch="////", lw=.5)
        ax.add_patch(Rectangle((float(risk), row-h/2), float(hi-risk), h,
                               **(style if row == top else dict(fc=GRID, lw=0))))
        ax.vlines([float(t) for t in ticks[1:-1] if t != risk],
                  row-h/2, row+h/2, color="white", lw=.42, alpha=.88)
    mid = (top+bottom)/2
    for pos in [float(a), float(b)]:
        ax.plot([pos, pos], [bottom+h/2, top-h/2], color=INK, ls=(0, (2, 2)), lw=.75)
    ax.annotate("", xy=(float(b), mid), xytext=(float(a), mid),
                arrowprops=dict(arrowstyle="<->", lw=1, shrinkA=0, shrinkB=0, color=INK))
    label(ax, float(a), mid, rf"Gap $\geq {w['gap']}$", ha="right", offset=(-7, 0))
    for pos in (lo, hi):
        label(ax, float(pos), .052, f"${pos}$", fontsize=9.5)
    ax.text(.5, -.065, rf"Each division is ${ticks[1]-lo}$", transform=ax.transAxes,
            ha="center", va="center", fontsize=9.5)


def figure_two(data):
    fig, axes = plt.subplots(1, 2, figsize=(6.96, 3.55))
    fig.subplots_adjust(left=.01, right=.99, bottom=.109, top=.915, wspace=.16)
    attack(axes[0], data)
    comparison(axes[1], data)
    return fig


MANIFEST = [
    {"id": "fig1", "title": "Voronoi cells and safe regions",
     "caption": "The circles about the three unit means are Gaussian density contours of radii 1/2 and 1. "
                "Eroding each 120° cell by a closed disk of radius 5 separates facing edges by 10 and places the apices of the closures at radius 10/√3."},
    {"id": "fig2", "title": "A wrong vertex and a certified risk gap",
     "caption": "For class 1, every x with ‖x‖ < 4 can reach the wrong vertex m₀ within budget 5. "
                "Applying the same argument to each class and using Markov’s inequality gives nearest-mean risk at least 13/16, exceeding the constant rule’s 2/3 by at least 7/48."},
]


def main():
    # Both plots consume exactly the JSON representation checked independently.
    data = json.loads(json.dumps(dataset()))
    manifest = [dict(entry, **{ext: f"figures/{entry['id']}.{ext}" for ext in ("pdf", "png")})
                for entry in MANIFEST]
    payload = json.dumps([data, manifest], sort_keys=True, separators=(",", ":")).encode()
    subject = "figures_data + manifest " + sha256(payload).hexdigest()
    hashes = {}
    for entry, draw in zip(manifest, (figure_one, figure_two)):
        fig = draw(data)
        for ext in ("pdf", "png"):
            path = OUT / (entry["id"]+"."+ext)
            metadata = {"Title": entry["title"], "Subject": subject}
            if ext == "pdf":
                metadata["CreationDate"] = None
            fig.savefig(path, dpi=240, bbox_inches="tight", pad_inches=.08, metadata=metadata)
            hashes[path.name] = sha256(path.read_bytes()).hexdigest()
        plt.close(fig)
    data["artifacts"] = hashes
    for name, record in [("figures_data", data), ("figures_manifest", manifest)]:
        (OUT/(name+".json")).write_text(json.dumps(record, indent=2, ensure_ascii=False)+"\n",
                                        encoding="utf-8")


if __name__ == "__main__":
    main()

