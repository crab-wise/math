#!/usr/bin/env python3
"""Render a symmetric family of RobeyThreeClassInterval.optimalThresholds.

All mathematical coordinates are computed before rendering.  The renderer
uses the JSON-round-tripped data.  A regular row uses epsilon = k/400, and its
integer root_floor isolates s = hi - epsilon.  The inserted row isolates
epsilon itself at equal priors.  In both cases the isolating interval is
[root_floor, root_floor + 1] / 10^32.  See the independent verifier for
rational certificates of the roots and of binary64 rounding.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr

OUT = Path(__file__).resolve().parent
getcontext().prec = 66
M, HALF, THIRD = D(3), D("0.5"), 1 / D(3)
SCALE = 10**32
RADIUS_DEN = 400
T_DEN = 80

INK, BLUE, TEAL = "#1e293b", "#2563eb", "#0d9488"
RED, AMBER, GRID = "#dc2626", "#d97706", "#e2e8f0"
RULE_COLOR = {"pair": TEAL, "common": BLUE}
CLASS_COLOR = [BLUE, AMBER, TEAL]
mpl.rcParams.update({
    "font.family": "DejaVu Serif", "mathtext.fontset": "dejavuserif",
    "font.size": 10, "axes.labelsize": 10.5, "axes.titlesize": 10.5,
    "xtick.labelsize": 9.5, "ytick.labelsize": 9.5,
    "text.color": INK, "axes.labelcolor": INK, "axes.edgecolor": INK,
    "xtick.color": INK, "ytick.color": INK, "axes.linewidth": .65,
    "axes.spines.top": False, "axes.spines.right": False,
    "xtick.major.width": .65, "ytick.major.width": .65,
    "xtick.major.size": 3, "ytick.major.size": 3,
    "grid.color": GRID, "grid.linewidth": .55, "axes.axisbelow": True,
    "pdf.fonttype": 42, "pdf.compression": 6,
    "path.simplify": False, "savefig.facecolor": "white",
})


def gaussian_normalizer():
    # Gauss-Legendre iteration for pi, with quadratic convergence.
    a, b, t, p = D(1), HALF.sqrt(), D(1)/4, 1
    for _ in range(7):
        m = (a+b)/2
        t -= p*(a-m)**2
        a, b, p = m, (a*b).sqrt(), 2*p
    pi = (a+b)**2/(4*t)
    return 1/(2*pi).sqrt()


NORMALIZER = gaussian_normalizer()


def phi(x):
    return NORMALIZER * (-x*x/2).exp()


def cdf(x):
    # Integral of the standard Gaussian via the positive series for
    # (Phi(x)-1/2)/phi(x) = x + x^3/3 + x^5/(3*5) + ...
    term = total = x
    k = 1
    while term:
        term *= x*x / (2*k+1)
        if total + term == total:
            break
        total += term
        k += 1
    return HALF + phi(x)*total


def threshold(a, b, u, v, e):
    if not u:
        return D("-Infinity")
    if not v:
        return D("Infinity")
    return (a+b)/2 + (u/v).ln()/(b-a-2*e)


def masses(q, e, l, h):
    # Binary.intervalMass, with the middle mass clipped at zero.
    side = (1-q)/2
    return (side*cdf(l-e+M), q*max(D(0), cdf(h-e)-cdf(l+e)),
            side*cdf(M-e-h))


def cuts(q, e):
    side = (1-q)/2
    c = threshold(-M, M, side, side, e)
    l = threshold(-M, D(0), side, q, e)
    h = threshold(D(0), M, q, side, e)
    return dict(common=(c, c), pair=(l, h))


def candidates(q, e):
    rules = cuts(q, e)
    c, _ = rules["common"]
    l, h = rules["pair"]
    common = 1-sum(masses(q, e, c, c))
    pair = 1-sum(masses(q, e, l, h)) if l <= h else None
    winner = "pair" if pair is not None and pair < common else "common"
    return common, pair, winner, rules[winner]


def switch_radius():
    # 3 times (R_pair - R_common) at q = 1/3 is strictly increasing.
    e = D(str(brentq(lambda x: 4*ndtr(x-1.5)-1-2*ndtr(x-3), 0, 1.5)))
    for _ in range(3):
        e -= (4*cdf(e-M/2)-1-2*cdf(e-M))/(4*phi(e-M/2)-2*phi(e-M))
    return e


def switch_prior(e):
    # d = M - 2e, s = hi - e, r = q / pi_+ = exp(d*s - d^2/2).
    # F = (R_common - R_pair)/(1-q) for s > 0. Its s derivative is
    # d*r*(Phi(s)-1/2), by the two weighted density crossing identities.
    x, m = float(e), float(M)
    gap = m-2*x

    def f(s):
        return ndtr(x-m)-ndtr(s-gap) + np.exp(gap*(s-gap/2))*(ndtr(s)-.5)

    s = D(str(brentq(f, 0, m/2+2/gap)))
    d = M-2*e
    base = cdf(M-e)
    for _ in range(3):
        factor = (d*(s-d/2)).exp()*(cdf(s)-HALF)
        s -= (cdf(d-s)-base+factor)/(d*factor)
    r = (d*(s-d/2)).exp()
    return s, r/(2+r)


def phase_data():
    cross = switch_radius()
    rows = []
    for k in [*range(20, 581), None]:
        if k is None:
            e, q, root = cross, THIRD, cross
            s = M/2-e
        else:
            e = D(k)/RADIUS_DEN
            s, q = switch_prior(e)
            root = s
        rc, rp, rule, _ = candidates(THIRD, e)
        if k is None:
            # This is the exact implicit root. Lean resolves equality to c,c.
            rp, rule = rc, "common"
        pair = cuts(q, e)["pair"]
        rows.append(dict(k=k, root_floor=int(root*SCALE), epsilon=float(e),
                         tie_prior=float(q), tie_outer=float((1-q)/2),
                         tie_lo=float(pair[0]), tie_hi=float(pair[1]),
                         tie_risk=float(1-sum(masses(q, e, 0, 0))),
                         common_risk=float(rc), pair_risk=float(rp), selected=rule))
    rows.sort(key=lambda row: row["epsilon"])
    # The equal-prior cuts are constant because log(1) = 0. Every row
    # evaluates the risks with its own radius, including the implicit root.
    fixed = {key: list(map(float, values)) for key, values in cuts(THIRD, cross).items()}
    return dict(epsilon_den=RADIUS_DEN, root_den=SCALE, prior_range=["0", "3/5"],
                slice_prior="1/3", slice_cuts=fixed, tie_selected="common",
                root_definition={
                    "bracket": "[root_floor, root_floor+1] / root_den",
                    "k_integer": "epsilon=k/epsilon_den, root=hi-epsilon>0, R(pair)=R(common)",
                    "k_null": "piZero=1/3, root=epsilon, R(pair)=R(common)"
                }, rows=rows)


def example(name, k, phase):
    i = next(i for i, row in enumerate(phase["rows"]) if row["k"] == k)
    e = D(k)/RADIUS_DEN
    rc, rp, rule, (l, h) = candidates(THIRD, e)
    # Null bounds denote infinite ends. Each finite end has its own
    # inclusion flag, and [] denotes the empty robust middle class.
    def intervals(delta):
        middle = ([float(l+delta), float(h-delta), True, True]
                  if l+delta <= h-delta else [])
        return [[None, float(l-delta), False, False], middle,
                [float(h+delta), None, False, False]]

    safe = intervals(e)
    # Closed spans of the *filled polygons* on the finite plotting window.
    # A point of zero measure can still be an open end of the safe set.
    def span(region):
        if not region:
            return []
        a, b, _, _ = region
        return [0 if a is None else int((a+6)*T_DEN),
                12*T_DEN if b is None else int((b+6)*T_DEN)]

    return dict(name=name, row=i, epsilon=float(e), rule=rule,
                cuts=[float(l), float(h)], risk=float(rp if rule == "pair" else rc),
                masses=list(map(float, masses(THIRD, e, l, h))),
                decision=intervals(D(0)), safe=safe, fill_spans=list(map(span, safe)))


def make_data():
    phase = phase_data()
    curves = []
    for j in range(-6*T_DEN, 6*T_DEN+1):
        t = D(j)/T_DEN
        curves.append([float(t), *[float(THIRD*phi(t-a)) for a in (-M, 0, M)]])
    return dict(model=dict(p=2, mu=["3/5", "4/5"], means=[-int(M), 0, int(M)], variance=1,
                           labels=["neg", "zero", "pos"]),
                phase=phase,
                densities=dict(t_den=T_DEN, columns=["t", "neg", "zero", "pos"],
                               rows=curves),
                examples=[example("A", 200, phase), example("B", 400, phase)])


def save(fig, name):
    for ext in ("pdf", "png"):
        metadata = {"Creator": "RobeyThreeClassInterval"}
        if ext == "pdf":
            metadata["CreationDate"] = None
        fig.savefig(OUT/f"{name}.{ext}", dpi=240, bbox_inches="tight",
                    pad_inches=.08, metadata=metadata)
    plt.close(fig)


def mark(ax, x, y, ex, offset):
    color = RULE_COLOR[ex["rule"]]
    ax.plot(x, y, "o", color=color, ms=6.2, mec="white", mew=1.05, zorder=7)
    ax.annotate(ex["name"], (x, y), textcoords="offset points", xytext=offset,
                weight="bold", ha="center", va="center", color=color, zorder=8)


def phase_figure(data):
    phase = data["phase"]
    rows = phase["rows"]
    col = lambda key: np.array([r[key] for r in rows])
    e, q = col("epsilon"), col("tie_prior")
    star = next(i for i, r in enumerate(rows) if r["k"] is None)
    eq = float(Fraction(phase["slice_prior"]))
    bottom, top = (float(Fraction(v)) for v in phase["prior_range"])
    fig, (left, right) = plt.subplots(1, 2, figsize=(7, 3.45))
    fig.subplots_adjust(left=.096, right=.985, bottom=.17, top=.89, wspace=.33)
    for ax in (left, right):
        ax.set_xlim(e[0], e[-1])
        ax.set_xticks([.25, .5, .75, 1, 1.25])
        ax.set_xlabel(r"Adversarial radius $\varepsilon$", labelpad=4)
        ax.grid()
    left.set_title(r"$\pi_- = \pi_+ = (1-\pi_0)/2$", pad=9)
    right.set_title(r"$\pi_- = \pi_0 = \pi_+ = 1/3$", pad=9)
    left.set_ylabel(r"Middle prior $\pi_0$", labelpad=4)
    left.set_ylim(bottom, top)
    left.set_yticks([0, .1, .2, eq, .4, .5, .6],
                    ["0", "0.1", "0.2", r"$1/3$", "0.4", "0.5", "0.6"])
    left.fill_between(e, q, top, color=TEAL, alpha=.115, lw=0)
    left.fill_between(e, bottom, q, color=BLUE, alpha=.095, lw=0)
    left.plot(e, q, lw=1.75, color=INK)
    left.axhline(eq, lw=1, color=INK, ls=(0, (4, 3)))
    for x, y, label, expr, color in [
        (.435, .50, "Two cuts", r"$c_+^* - c_-^* > 2\varepsilon$", TEAL),
        (1.025, .153, "Common cut", r"$c_-^* = c_+^* = 0$", BLUE),
    ]:
        left.text(x, y, label, ha="center", va="bottom", color=color, weight="bold")
        left.annotate(expr, (x, y), xytext=(0, -3), textcoords="offset points",
                      ha="center", va="top")

    right.set_ylabel(r"Robust risk $R_\varepsilon$", labelpad=4)
    right.set_ylim(.06, .68)
    right.set_yticks(np.arange(1, 7)/10)
    # At the shared endpoint both curves have exactly the same ordinate.
    for name in ("pair", "common"):
        risk = col(name+"_risk")
        color = RULE_COLOR[name]
        active = col("selected") == name
        active[star] = True
        inactive = ~active
        inactive[star] = True
        right.plot(e[inactive], risk[inactive], lw=1.35, color=color,
                   ls=(0, (4, 2.6)))
        right.plot(e[active], risk[active], lw=2.35, color=color, zorder=4)
    right.text(.135, .365, "Common cut", color=BLUE, weight="bold")
    right.text(.14, .25, "Two cuts", color=TEAL, weight="bold")
    right.vlines(e[star], .06, rows[star]["pair_risk"], color=RED,
                 lw=1, linestyles=(0, (2, 2)))
    right.text(e[star]+.035, .125, rf"$\varepsilon_{{\ast}}$ ≈ {e[star]:.5f}",
               color=RED, fontsize=10)
    for ax, y in ((left, eq), (right, rows[star]["common_risk"])):
        ax.plot(e[star], y, "o", ms=5.7, color=RED, mec="white", mew=.9, zorder=6)
    for ex in data["examples"]:
        first = ex["name"] == "A"
        mark(left, ex["epsilon"], eq, ex, (0, 11 if first else -12))
        mark(right, ex["epsilon"], ex["risk"], ex, (7, -10) if first else (0, -12))
    save(fig, "fig1")


def density_figure(data):
    fig, axes = plt.subplots(2, 1, figsize=(7, 3.6))
    fig.subplots_adjust(left=.10, right=.984, bottom=.20, top=.91, hspace=.86)
    samples = np.array(data["densities"]["rows"])
    t = samples[:, 0]
    for ax, ex in zip(axes, data["examples"]):
        l, h = ex["cuts"]
        ax.set_xlim(t[0], t[-1])
        ax.set_ylim(0, .15)
        ax.set_yticks([0, .05, .1], ["0", "0.05", "0.10"])
        ax.set_xticks(np.arange(t[0], t[-1]+1))
        # A separate, categorical strip keeps near-zero tails from looking
        # like robustly correct intervals. Only t is a data coordinate here.
        strip = -.18
        track = ax.get_xaxis_transform()
        ax.spines["bottom"].set_position(("axes", strip))
        ax.spines["bottom"].set_color(GRID)
        ax.text(-.018, strip, "Safe", transform=ax.transAxes, ha="right",
                va="center", fontsize=9.5)
        ax.grid(axis="y")
        for c in sorted(set(ex["cuts"])):
            ax.axvline(c, color=INK, ls=(0, (3, 2.5)), lw=1, zorder=2)
        for i, (safe, color) in enumerate(zip(ex["safe"], CLASS_COLOR)):
            y = samples[:, i+1]
            ax.plot(t, y, lw=1.65, color=color, zorder=4)
            if not safe:
                continue
            label = ("-1", "0", "+1")[i]
            ax.text(data["model"]["means"][i], .071, rf"$y={label}$",
                    ha="center", va="center", fontsize=9.5, color=INK)
            a, b, ca, cb = safe
            first, last = ex["fill_spans"][i]
            keep = slice(first, last+1)
            ax.fill_between(t[keep], y[keep], color=color, alpha=.225, lw=0)
            ax.plot(t[[first, last]], [strip]*2, lw=2.5, color=color, solid_capstyle="butt",
                    transform=track, clip_on=False, zorder=5)
            for end, closed in ((a, ca), (b, cb)):
                if end is not None:
                    ax.plot(end, strip, "o", ms=4.5, mec=color, mew=1.15, transform=track,
                            mfc=color if closed else "white", zorder=7, clip_on=False)
        ax.text(.002, 1.03, ex["name"], transform=ax.transAxes, weight="bold",
                color=RULE_COLOR[ex["rule"]], va="bottom", fontsize=10.5)
        ax.text(.053, 1.03, rf"$\varepsilon={ex['epsilon']:g}$", va="bottom",
                transform=ax.transAxes)
        cuts = (rf"$c_-^*={l:g},\quad c_+^*={h:g}$" if l != h
                else rf"$c_-^*=c_+^*={h:g}$")
        ax.text(.5, 1.03, cuts, transform=ax.transAxes, ha="center", va="bottom")
        ax.text(.998, 1.03, rf"$R_\varepsilon^*\approx {ex['risk']:.4f}$",
                transform=ax.transAxes, ha="right", va="bottom")
    fig.text(.003, .525, r"Weighted density $\pi_y\,\varphi(t-\lambda_y)$",
             va="center", rotation=90, fontsize=10)
    axes[1].set_xlabel(r"Projection $t=\langle\mu,x\rangle$", labelpad=3)
    save(fig, "fig2")


def manifest(data):
    star = next(r for r in data["phase"]["rows"] if r["k"] is None)
    return [
        dict(id="fig1", pdf="figures/fig1.pdf", png="figures/fig1.png",
             title="When the optimal cuts coincide",
             caption=("For means −3, 0, 3 and equal outer priors, the common cut wins on and "
                      "below the dark curve. At equal priors (dashed horizontal), the solid "
                      f"risk curves trace the minimum and meet at ε* ≈ {star['epsilon']:.5f}.")),
        dict(id="fig2", pdf="figures/fig2.pdf", png="figures/fig2.png",
             title="Robustly correct intervals at equal priors",
             caption=("Dashed lines mark the optimal cuts and shading shows the safe mass "
                      "under each prior-weighted Gaussian, with open or filled dots for excluded "
                      "or included endpoints. The safe middle interval is [−1, 1] at ε = 0.5 "
                      "and empty at ε = 1.")),
    ]


def main():
    data = json.loads(json.dumps(make_data(), allow_nan=False))
    phase_figure(data)
    density_figure(data)
    entries = manifest(data)
    data["artifacts"] = {
        path.name: sha256(path.read_bytes()).hexdigest()
        for entry in entries for path in (OUT.parent/entry["pdf"], OUT.parent/entry["png"])
    }
    for name, record in (("figures_data", data), ("figures_manifest", entries)):
        (OUT/f"{name}.json").write_text(
            json.dumps(record, ensure_ascii=False, allow_nan=False, indent=2)+"\n",
            encoding="utf-8")


if __name__ == "__main__":
    main()
