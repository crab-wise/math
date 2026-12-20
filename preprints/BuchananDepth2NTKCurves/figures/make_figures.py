"""Two vector figures for the explicit n=0 family member of solved_positive.

Every array is indexed by integers in an exact parametrization. Decimal arithmetic
is used only to render the real expressions. The separate verifier encloses each
real value independently and checks its rounding to binary64.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import patheffects
import numpy as np

HERE = Path(__file__).resolve().parent
N = 0
DEN = 512                     # angles are k*pi/DEN
HALF = DEN // 2
TIMES = [j * HALF for j in range(4)]
STEPS = 64                    # normalized chords on the minimizing great circle
B = F(1, N+3)
A2 = 1-B**2
V2 = A2+4*B**2
U = A2*B
TERMS = [(1, 0, 0, 2), (-1, 1, 1, 2), (2, 0, 1, 3)]
WEIGHTS = [1]*4+[-1]*4
VIEW = [[0, 5, 0], [-3, 0, 4], [4, 0, 3]]


def decimal(r):
    return D(r.numerator) / r.denominator


getcontext().prec = 78


def pi_agm():
    """Gauss-Legendre iteration."""
    a, b, c = D(1), D(1)/D(2).sqrt(), D(1)/4
    for j in range(8):
        mean = (a+b)/2
        c -= 2**j * (a-mean)**2
        a, b = mean, (a*b).sqrt()
    return (a+b)**2/(4*c)


PI = pi_agm()
a, b = decimal(A2).sqrt(), decimal(B)


@lru_cache(None)
def cos_grid(k):
    """cos(k*pi/DEN), reduced to the first quadrant with exact axis values."""
    if k < 0 or k >= 2*DEN:
        return cos_grid(k % (2*DEN))
    if k > DEN:
        return cos_grid(2*DEN-k)
    if k > HALF:
        return -cos_grid(DEN-k)
    if k == HALF:
        return D(0)
    z = -(PI*k/DEN)**2
    term = total = D(1)
    j = 0
    while term:
        j += 2
        term *= z / (j*(j-1))
        if total+term == total:
            break
        total += term
    return total


def acos(x):
    """Half-angle reduction followed by the power series of arcsin."""
    if x < 0:
        return PI-acos(-x)
    if x == 1:
        return D(0)
    if x == 0:
        return PI/2
    y = (1-x)/2
    for _ in range(2):
        y = (1-(1-y).sqrt())/2
    term = total = y.sqrt()
    j = 1
    while True:
        term *= (j*j)*y / ((j+1)*(j+2))
        if total+term == total:
            return 8*total
        total += term
        j += 2


def kernels(t):
    """Both second components of Statement.kernelRec, with one and two steps."""
    q = theta = t
    out = []
    for _ in (2, 3):
        d = (PI-acos(q))/PI
        q = (1-q*q).sqrt()/PI + q*d
        theta = q + theta*d
        out.append(theta)
    return out


def point(k):
    return (a*cos_grid(k), a*cos_grid(HALF-k),
            b*cos_grid(2*k), b*cos_grid(HALF-2*k))


def cubic(x):
    return sum(c*x[i]*x[j]*x[h] for c, i, j, h in TERMS)


def view(x):
    """Stereographic projection from e3 followed by an orthonormal view."""
    scale = 5*(1-x[3])
    return tuple(sum(c*u for c, u in zip(row, x[:3]))/scale for row in VIEW)


@lru_cache(None)
def inner(k):
    # Geometry.point_inner. Fix the exact diagonal before taking arccos.
    if k % (2*DEN) == 0:
        return D(1)
    return decimal(A2)*cos_grid(k) + decimal(B**2)*cos_grid(2*k)


@lru_cache(None)
def sections(k):
    z = inner(k)
    return kernels(z), kernels(-z)


def response(k):
    # Shallow.shallow_top's signed functional, now applied to both kernels.
    pairs = [sections((k-j) % (2*DEN)) for j in TIMES]
    values = [p[0] for p in pairs] + [p[1] for p in pairs]
    s2, s3 = (sum(w*v[h] for w, v in zip(WEIGHTS, values)) for h in (0, 1))
    if abs(s2) > D('1e-65'):
        raise ArithmeticError("nonzero shallow response")
    # At the midpoints the four inner products are paired opposites.
    if k % HALF == HALF//2:
        if abs(s3) > D('1e-65'):
            raise ArithmeticError("midpoint symmetry lost")
        s3 = D(0)
    return D(0), s3


def build():
    exact = {
        "n": N, "dimension": 4, "b": str(B), "a_squared": str(A2),
        "speed_squared": str(V2), "pair_length_squared_over_pi_squared": str(9*V2),
        "curvature_squared": str(9*A2*B**2/V2**2), "cos_delta": str(1-2*B**2),
        "u": str(U), "cubic_terms_cijk": TERMS, "radius_over_pi": str(8/U),
        "family_bound_over_pi": str(16/B), "depths": [2, 3],
        "denominator": DEN, "phase_indices": [0, TIMES[-1]], "angle_indices": [0, DEN],
        "times": TIMES, "weights": WEIGHTS, "closest_indices": [0, DEN],
        "chord_steps": STEPS,
        "view_matrix_over_5": VIEW,
        "formulas": {
            "grid": "t=k*pi/denominator, k inclusive, s=sqrt(speed_squared)*t",
            "plus": "p(t)=(a*cos(t),a*sin(t),b*cos(2*t),b*sin(2*t)), a=sqrt(a_squared)",
            "minus": "-p(t)",
            "distance": "arccos(dot(p(0),x))",
            "view": "view_matrix_over_5 @ x[0:3] / (5*(1-x[3]))",
            "geodesic": "normalize((1-r)*p(0)-r*p(pi)), r=j/chord_steps, 0<=j<=chord_steps",
            "angular": "theta_L(cos(t)), theta_L(z)=kernelRec(z,L-1).2",
            "response": "sum_i weights[i]*theta_L(dot(x,z[i])), z=(plus[times],minus[times])",
            "separator": "sum(c*x[i]*x[j]*x[k] for c,i,j,k in cubic_terms_cijk)/u",
        }
    }
    data = {"exact": exact, "phase": [], "angular": [], "geodesic": []}
    for key in ("plus", "minus"):
        data[key] = {name: [] for name in
                     ("point", "view", "distance", "response2", "response3", "separator")}
    for k in range(TIMES[-1]+1):
        t = PI*k/DEN
        data["phase"].append(t)
        if k <= DEN:
            z = cos_grid(k)
            data["angular"].append([t, z, *kernels(z)])
        s2, s3 = response(k)
        for key, sign in (("plus", 1), ("minus", -1)):
            arc = data[key]
            x = tuple(sign*r for r in point(k))
            arc["point"].append(x)
            arc["view"].append(view(x))
            arc["distance"].append(acos(sign*inner(k)))
            arc["response2"].append(sign*s2)
            arc["response3"].append(sign*s3)
            arc["separator"].append(cubic(x)/decimal(U))
    for j in range(STEPS+1):
        # Both endpoints have x0=a and x1=x3=0. The normalized chord
        # traverses exactly the short great-circle segment in their plane.
        z = b*(STEPS-2*j)/STEPS
        norm = (a*a+z*z).sqrt()
        x = (a/norm, D(0), z/norm, D(0))
        data["geodesic"].append([*x, *view(x)])
    return data


INK, BLUE, TEAL, RED, AMBER, GRID = (
    "#1e293b", "#2563eb", "#0d9488", "#dc2626", "#d97706", "#e2e8f0")
CLASSES = (("plus", BLUE), ("minus", RED))
mpl.rcParams.update({
    "font.family": "DejaVu Serif", "mathtext.fontset": "dejavuserif",
    "font.size": 10, "axes.titlesize": 10.5, "axes.labelsize": 10,
    "xtick.labelsize": 9.5, "ytick.labelsize": 9.5,
    "axes.edgecolor": INK, "text.color": INK, "axes.labelcolor": INK,
    "xtick.color": INK, "ytick.color": INK, "axes.linewidth": 0.65,
    "axes.spines.right": False, "axes.spines.top": False,
    "lines.solid_capstyle": "round", "lines.solid_joinstyle": "round",
    "axes.axisbelow": True, "grid.color": GRID, "grid.linewidth": 0.55,
    "pdf.fonttype": 42, "path.simplify": False, "savefig.facecolor": "white",
})
PHASE_TICKS = [r"$0$", r"$\pi/2$", r"$\pi$", r"$3\pi/2$"]


def title(ax, text):
    ax.set_title(text, loc="left", pad=11, fontweight="bold")


def axes(ax, xlabel, xticks, xlabels, yticks, ylabels=None):
    ax.set_xticks(xticks, xlabels)
    ax.set_yticks(yticks, ylabels)
    ax.set_xlabel(xlabel, labelpad=4)
    ax.tick_params(axis="both", length=2.8, width=.65, pad=4)
    ax.grid(True)


def label(ax, xy, text, color, offset=(0, 0), align="center"):
    return ax.annotate(text, xy, offset, textcoords="offset points", ha=align, va="center",
                       fontsize=10, color=color, annotation_clip=False)


def geometry(d):
    fig = plt.figure(figsize=(7, 3.4))
    left = fig.add_axes([.017, .17, .447, .73])
    right = fig.add_axes([.562, .17, .414, .73])
    t = np.array(d["phase"])
    ids = d["exact"]["times"]
    title(left, r"(a)  Antipodal arcs on $S^3$")
    left.set_aspect("equal", adjustable="datalim")
    left.set_xlim(-1.23, 1.23)
    left.set_ylim(-.97, .97)
    left.set_axis_off()
    path = np.array(d["geodesic"])[:, 4:]
    left.plot(*path[:, :2].T, color=INK, lw=1.35, ls=(0, (2, 1.8)))
    label(left, path[STEPS//2, :2], r"$\Delta$", INK, (-10, 0))
    # Draw back to front at the projected crossings. On the first quarter
    # turn the positive arc passes in front, on the rest it passes behind.
    plus, minus = (np.array(d[key]["view"]) for key, _ in CLASSES)
    for curve, color in ((plus[ids[1]:], BLUE), (minus, RED), (plus[:ids[1]+1], BLUE)):
        left.plot(*curve[:, :2].T, color=color, lw=2.6,
                  path_effects=[patheffects.withStroke(linewidth=5.5, foreground="white")])
    for curve, color in ((plus, BLUE), (minus, RED)):
        left.plot(*curve[ids, :2].T, "o", ms=6.5, mfc=color, mec="white", mew=1.05)
    label(left, plus[ids[2], :2], r"$M_+$", BLUE, (7, 7), "left")
    minus_label = label(left, minus[ids[2], :2], r"$M_-$", RED, (7, -7), "left")
    label(left, plus[0, :2], r"$p_+(0)$", BLUE, (-7, 3), "right")
    label(left, minus[0, :2], r"$p_-(0)$", RED, (7, -3), "left")

    title(right, r"(b)  Spherical distance from $p_+(0)$")
    axes(right, r"Phase $t$", t[ids], PHASE_TICKS, t[ids[:3]], PHASE_TICKS[:3])
    right.set_xlim(0, t[-1])
    right.set_ylim(0, t[DEN])
    for key, color in CLASSES:
        y = np.array(d[key]["distance"])
        right.plot(t, y, color=color, lw=1.9)
        right.plot(t[ids], y[ids], "o", mfc=color, mec="white", mew=.8, ms=5.4, clip_on=False, zorder=4)
    label(right, (t[HALF//2], d["plus"]["distance"][HALF//2]),
          r"$p_+(t)$", BLUE, (16, -11))
    label(right, (t[HALF//2], d["minus"]["distance"][HALF//2]),
          r"$p_-(t)$", RED, (16, 11))
    closest = d["exact"]["closest_indices"][1]
    cos_delta = d["exact"]["cos_delta"].replace("/", r"\,/\,")
    label(right, (t[closest], d["minus"]["distance"][closest]),
          rf"$\Delta=\arccos({cos_delta})$", INK, (0, -15))
    return fig, (minus_label,)


def profiles(d):
    fig = plt.figure(figsize=(7, 3.4))
    left = fig.add_axes([.053, .17, .406, .73])
    right = fig.add_axes([.567, .17, .409, .73])
    t = np.array(d["phase"])
    ids = d["exact"]["times"]
    alpha, _, theta2, theta3 = np.array(d["angular"]).T
    title(left, r"(a)  ReLU tangent kernels")
    axes(left, r"Angle $\alpha$", alpha[::DEN//4],
         [r"$0$", r"$\pi/4$", r"$\pi/2$", r"$3\pi/4$", r"$\pi$"], [0, 1, 2, 3])
    left.set_xlim(0, alpha[-1])
    left.set_ylim(-.25, 3.08)
    for vals, color in ((theta2, AMBER), (theta3, TEAL)):
        left.plot(alpha, vals, color=color, lw=2)
    k = DEN//3
    label(left, (alpha[k], theta3[k]), r"$\Theta_3(\cos\alpha)$", TEAL, (6, 16), "left")
    label(left, (alpha[k], theta2[k]), r"$\Theta_2(\cos\alpha)$", AMBER, (0, -19), "right")

    title(right, r"(b)  Signed response and separator")
    axes(right, r"Phase $t$", t[ids], PHASE_TICKS, [-1, -.5, 0, .5, 1],
         [r"$-1$", r"$-0.5$", r"$0$", r"$0.5$", r"$1$"])
    right.set_xlim(0, t[-1])
    right.set_ylim(-1.08, 1.08)
    for (key, color), sign, sub in zip(CLASSES, (1, -1), ("+", "-")):
        y = np.array(d[key]["response3"])
        f = np.array(d[key]["separator"])
        right.plot(t, f, color=color, lw=1.6, ls=(0, (4, 2)))
        right.plot(t, y, color=TEAL, lw=1.8)
        right.plot(t[ids], y[ids], "o", ms=5, mfc=TEAL, mec="white", mew=.8, clip_on=False, zorder=4)
        label(right, (t[HALF//2], f[0]), rf"$f(p_{sub}(t))$", color, (0, -10*sign))
        label(right, (t[HALF+HALF//2], y[HALF]), rf"$S_3(p_{sub}(t))$", TEAL, (0, -2*sign))
    right.plot(t, d["plus"]["response2"], color=AMBER, lw=1.8)
    label(right, (t[DEN], 0), r"$S_2=0$", AMBER, (0, 9))
    return fig, ()


CAPTIONS = [
    ("Antipodal arcs and their minimum angle",
     r"At $b=1/3$, the stereographic view marks $t=j\pi/2$ for $j=0,1,2,3$ on "
     r"$p_\pm(t)=\pm(a\cos t,a\sin t,b\cos 2t,b\sin 2t)$ with $a=\sqrt{8}/3$. "
     r"The dashed geodesic from $p_+(0)$ to $p_-(\pi)$ attains $\Delta=\arccos(7/9)$."),
    ("Depth two cancellation and a depth three separator",
     r"For $x_j=p_+(j\pi/2)$, the signed sum "
     r"$S_L(x)=\sum_{j=0}^3[\Theta_L(x,x_j)-\Theta_L(x,-x_j)]$ vanishes identically at depth two. "
     r"The cubic $f=27\,\mathrm{cubic}/8$ has $f(p_\pm(t))=\pm1$ and depth-three RKHS norm at most $27\pi$."),
]


def main():
    path = HERE/"figures_data.json"
    path.write_text(json.dumps(build(), default=float, ensure_ascii=False, allow_nan=False,
                               separators=(",", ":"))+"\n", encoding="utf-8")
    # Draw strictly from the serialized arrays, including markers and endpoints.
    raw = path.read_bytes()
    d = json.loads(raw)
    stamp = "figures_data.json sha256=" + sha256(raw).hexdigest()
    manifest = []
    for i, draw in enumerate((geometry, profiles), start=1):
        fid = f"fig{i}"
        name, caption = CAPTIONS[i-1]
        fig, png_outlines = draw(d)
        for fmt, key in (("pdf", "Subject"), ("png", "Description")):
            metadata = {"Title": name, key: stamp}
            if fmt == "pdf":
                metadata["CreationDate"] = None  # Keep repeated builds byte-identical.
            else:
                # Agg's mathtext bitmap clips the lower serifs and subscript of M_-.
                # Draw the full glyph outlines directly on the PNG canvas.
                for annotation in png_outlines:
                    annotation.set_path_effects([patheffects.Normal()])
            fig.savefig(HERE/f"{fid}.{fmt}", dpi=240, bbox_inches="tight", pad_inches=.08,
                        metadata=metadata)
        plt.close(fig)
        manifest.append(dict(id=fid, pdf=f"figures/{fid}.pdf", png=f"figures/{fid}.png",
                             title=name, caption=caption))
    (HERE/"figures_manifest.json").write_text(
        json.dumps(manifest, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
