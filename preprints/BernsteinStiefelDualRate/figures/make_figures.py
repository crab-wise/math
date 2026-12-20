"""Plot an exact two-dimensional family for BernsteinStiefelDualRate."""

from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

import matplotlib.pyplot as plt


HERE = Path(__file__).resolve().parent
INK, BLUE, TEAL = "#1e293b", "#2563eb", "#0d8277"
MANIFEST = [{
    "id": "fig1",
    "pdf": "figures/fig1.pdf",
    "png": "figures/fig1.png",
    "title": "Hessian spectrum and local contraction",
    "caption": (
        "For B = I and A a two-dimensional skew matrix of spectral norm a, "
        "the least Hessian eigenvalue at zero attains the curvature bound "
        "4/(1 + a²)^(3/2). At a = 3/4 the sharp local factor ρ and its upper "
        "bound q are shown for 0 < α < 1/2, with open circles at the limits."
    ),
}]


def compute():
    # A = a J, B = I. At Z = 0 the positive square root is s I.
    # Parametrize s² - a² = 1 so all the coordinates are rational.
    spectrum = []
    for i in range(241):
        t = Fraction(i, 360)
        a = 2*t / (1 - t*t)
        s = (1 + t*t) / (1 - t*t)
        # The trace-free plane has eigenvalue 4/s³, the scalar line 4/s.
        spectrum.append(dict(a=a, s=s, mu=4/s**3, lambda_max=4/s))

    sample = next(row for row in spectrum if row["a"] == Fraction(3, 4))
    mu, largest = sample["mu"], sample["lambda_max"]
    L = Fraction(4)
    # Each factor is piecewise linear. Include both corners and endpoint limits.
    rates = []
    for alpha in (0, 2/(mu + L), 2/(mu + largest), 2/L):
        slow = abs(1 - alpha*mu)
        rates.append(dict(alpha=alpha, rho=max(slow, abs(1 - alpha*largest)),
                          q=max(slow, abs(1 - alpha*L))))
    return dict(J=[[0, -1], [1, 0]], B=[[1, 0], [0, 1]], Z=[[0, 0], [0, 0]],
                spectrum=spectrum, rate_a=sample["a"], smoothness=L, rates=rates)


def draw(data):
    plt.rcParams.update({
        "font.family": "DejaVu Serif", "mathtext.fontset": "dejavuserif",
        "font.size": 10, "axes.titlesize": 10.5, "axes.titleweight": "bold",
        "text.color": INK, "axes.labelcolor": INK, "axes.edgecolor": "#94a3b8",
        "xtick.color": INK, "ytick.color": INK, "pdf.fonttype": 42,
        "axes.spines.top": False, "axes.spines.right": False,
        "axes.axisbelow": True, "grid.color": "#e2e8f0", "grid.linewidth": .6,
    })
    fig, (left, right) = plt.subplots(1, 2, figsize=(7, 3.35), layout="constrained")
    for ax in (left, right):
        ax.grid()
        ax.tick_params(length=0, pad=5, labelsize=9.5)
        ax.set_facecolor("white")

    rows = data["spectrum"]
    a = [float(row["a"]) for row in rows]
    left.set(title="Hessian at the minimizer", xlabel=r"Skew norm $a=\Vert A\Vert_2$",
             ylabel="Curvature", xticks=[0, .6, 1.2, 1.8, 2.4], yticks=range(5),
             xlim=(0, a[-1]), ylim=(0, 4.15))
    left.axvline(float(data["rate_a"]), color="#94a3b8", ls=":", lw=1.2)
    for key, color in [("lambda_max", BLUE), ("mu", TEAL)]:
        y = [float(row[key]) for row in rows]
        left.plot(a, y, color=color, lw=2.1)
        i = a.index(float(data["rate_a"]))
        left.plot(a[i], y[i], "o", color=color, mec="white", ms=6)
    left.text(1.23, 2.9, r"$\lambda_{\max}=4/s$", color=BLUE)
    left.text(1.22, 1.36, r"$\mu=4/s^3$", color=TEAL)
    left.text(1.05, 3.72, r"$s=\sqrt{1+a^2}$", color=INK)

    rows = data["rates"]
    alpha = [float(row["alpha"]) for row in rows]
    right.set(title=r"Local rate at $a=3/4$", xlabel=r"Step size $\alpha$",
              ylabel="Contraction factor", xticks=[0, .1, .2, .3, .4, .5],
              yticks=[.2, .4, .6, .8, 1], xlim=(-.01, .515), ylim=(.15, 1.04))
    for key, color, style, label in [
        ("rho", TEAL, "-", r"Sharp factor $\rho$"),
        ("q", BLUE, "--", r"Upper bound $q$"),
    ]:
        y = [float(row[key]) for row in rows]
        right.plot(alpha, y, style, color=color, lw=2, label=label)
        i = y.index(min(y))
        right.plot(alpha[i], y[i], "o", color=color, ms=6, mec="white")
        right.plot(alpha, y, "o", markevery=[0, -1], color=color, mfc="white",
                   ms=5, mew=1.3)
    right.legend(loc="lower left", frameon=False, fontsize=9.5, handlelength=1.8)

    for ext in ("pdf", "png"):
        path = HERE / f"fig1.{ext}"
        metadata = {"CreationDate": None} if ext == "pdf" else {}
        fig.savefig(path, dpi=240, bbox_inches="tight", pad_inches=.08, metadata=metadata)
    plt.close(fig)


def main():
    data = compute()
    draw(data)
    data["sha256"] = {ext: sha256((HERE / f"fig1.{ext}").read_bytes()).hexdigest()
                      for ext in ("pdf", "png")}
    for name, obj in [("figures_manifest", MANIFEST), ("figures_data", data)]:
        # Fractions are exported as numerator/denominator strings without rounding.
        (HERE / f"{name}.json").write_text(
            json.dumps(obj, default=str, ensure_ascii=False, indent=2, allow_nan=False) + "\n",
            encoding="utf-8")


if __name__ == "__main__":
    main()
