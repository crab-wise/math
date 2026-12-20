"""Draw a full-rank orbit of the Stiefel alternating projections."""

from hashlib import sha256
import json
from math import hypot
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np


HERE = Path(__file__).resolve().parent
INK, BLUE, TEAL, OCHRE = "#1e293b", "#2563eb", "#0d857d", "#be6008"
GRID = "#e2e8f0"


def orbit(steps):
    """W = [e1,e2], A = [e2,-x e1 + y e3], with x² + y² = 1.

    The tangent projection has orthogonal columns s e2 and -s e1 + y e3,
    where s = (1+x)/2. Thus H = diag(s,t) with t = sqrt(s²+y²).
    Both diagonal entries are at least 1/2 throughout. Normalization gives
    x'² = (1+x)/(5-3x), so x'²-x² = (1-x)²(1+3x)/(5-3x).
    Starting at x = 0, x increases to the only fixed point in [0,1], x = 1.
    """
    x, y = 0.0, 1.0
    delta = 1 - (1 - x) / 2  # 1 minus the initial operator-norm residual
    points, projections, drop, lower = [[x, y]], [], [], []
    for _ in range(steps):
        s = (1 + x) / 2
        projections.append([s, y])
        t = hypot(s, y)
        u, v = s / t, y / t
        # Each column contributes ((1-x)/2)^2 to the energy.
        drop.append(((1 - x)**2 - (1 - u)**2) / 2)
        lower.append(delta * ((x - u)**2 + (y - v)**2))
        x, y = u, v
        points.append([x, y])

    return {
        "W": [[1, 0], [0, 1], [0, 0], [0, 0]],
        "A0": [[0, 0], [1, 0], [0, 1], [0, 0]],
        "coordinates": "Second column in the basis (-e1, e3)",
        "recurrence": "s=(1+x)/2, t=sqrt(s^2+y^2), (x',y')=(s/t,y/t)",
        "A": points, "Y": projections, "limit": [1, 0],
        "k": list(range(steps)), "delta": delta,
        "energy_drop": drop, "step_lower_bound": lower,
        # Exact unit arc samples encoded as (a/c, b/c).
        "arc_abc": [[2*128*i, 128**2-i**2, 128**2+i**2] for i in range(129)],
    }


def geometry(ax, data):
    a, p = np.array(data["A"]), np.array(data["Y"])
    x, y, z = np.array(data["arc_abc"]).T
    ax.plot(x/z, y/z, color="#94a3b8", lw=1.25)
    ax.scatter(*a[4:].T, s=8, color=BLUE, zorder=3)
    for k in range(3):
        for start, end, color in ((a[k], p[k], OCHRE), (p[k], a[k+1], TEAL)):
            ax.annotate("", end, start, arrowprops=dict(
                arrowstyle="->", color=color, lw=1.45, shrinkA=2, shrinkB=3,
                mutation_scale=8))
        ax.annotate(fr"$Y_{k}$", p[k], (5, 4), textcoords="offset points", color=OCHRE)
    ax.scatter(*p[:3].T, s=15, marker="s", color=OCHRE, zorder=4)
    ax.scatter(*a[:4].T, s=24, color=BLUE, zorder=4)
    for k, offset in enumerate([(0, -16), (-19, -8), (-20, -7), (-20, -8)]):
        ax.annotate(fr"$A_{k}$", a[k], offset, textcoords="offset points", color=BLUE)
    ax.scatter(*data["limit"], s=36, marker="D", color=INK, zorder=4)
    ax.annotate("$L$", data["limit"], (-16, 4), textcoords="offset points")
    ax.set(aspect="equal", xlim=(-.05, 1.1), ylim=(-.05, 1.1),
           xlabel=r"Component along $-e_1$", ylabel=r"Component along $e_3$",
           xticks=[0, .5, 1], yticks=[0, .5, 1])
    ax.set_title("(a)  Second column", loc="left")


def descent(ax, data):
    ax.semilogy(data["k"], data["energy_drop"], "o-", color=BLUE,
                label=r"$E_k-E_{k+1}$")
    ax.semilogy(data["k"], data["step_lower_bound"], "s--", color=TEAL,
                label=r"$\delta\,\|A_{k+1}-A_k\|_F^2$")
    ax.set(xlabel=r"Iteration $k$", xticks=[0, 8, 16, 24, 32],
           yticks=10.**np.arange(-6, 1), ylim=(1e-6, 1), xlim=(-1, 33))
    ax.minorticks_off()
    ax.legend(loc="upper right", framealpha=1, edgecolor="none", handlelength=1.7)
    ax.set_title(r"(b)  Energy decrease, $\delta=1/2$", loc="left")


def main():
    data = orbit(33)
    plt.rcParams.update({
        "font.family": "DejaVu Serif", "mathtext.fontset": "dejavuserif",
        "font.size": 10, "axes.titlesize": 10.5, "axes.titlepad": 8,
        "text.color": INK, "axes.labelcolor": INK, "axes.edgecolor": "#94a3b8",
        "axes.spines.top": False, "axes.spines.right": False,
        "xtick.color": INK, "ytick.color": INK, "axes.axisbelow": True,
        "axes.grid": True, "grid.color": GRID, "grid.linewidth": .65,
        "lines.markersize": 3.4, "lines.linewidth": 1.5, "pdf.fonttype": 42,
    })
    fig, (left, right) = plt.subplots(1, 2, figsize=(7, 3.5))
    fig.subplots_adjust(left=.10, bottom=.16, right=.98, top=.89, wspace=.35)
    geometry(left, data)
    descent(right, data)

    item = {
        "id": "fig1", "title": "Alternating projections and energy decrease",
        "caption": (
            "For W = [e₁, e₂] and A₀ = [e₂, e₃] in four dimensions, the first three "
            "tangent projections Yₖ and polar updates are shown with the second columns "
            "of the iterates through A₃₃ and their limit L. The drop in squared Frobenius "
            "distance to the tangent space exceeds half the squared step length at each "
            "displayed iteration."
        ),
    }
    data["sha256"] = {}
    for ext in ("pdf", "png"):
        path = HERE / f"fig1.{ext}"
        metadata = {"CreationDate": None} if ext == "pdf" else {}
        fig.savefig(path, dpi=240, bbox_inches="tight", pad_inches=.08, metadata=metadata)
        item[ext] = f"figures/{path.name}"
        data["sha256"][ext] = sha256(path.read_bytes()).hexdigest()
    plt.close(fig)
    for name, obj in (("figures_data", data), ("figures_manifest", [item])):
        (HERE / f"{name}.json").write_text(
            json.dumps(obj, ensure_ascii=False, indent=2, allow_nan=False) + "\n",
            encoding="utf-8")


if __name__ == "__main__":
    main()
