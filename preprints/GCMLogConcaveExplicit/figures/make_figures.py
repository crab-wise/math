#!/usr/bin/env python3
"""Generate publication-grade computed figures for GCMLogConcaveExplicit from exact verified data."""
from dataclasses import replace
from decimal import Decimal, Inexact, localcontext
from fractions import Fraction as Q
import json
import math
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent
WORK = PAPER.parents[1] / "work" / "GCMLogConcaveExplicit"

sys.dont_write_bytecode = True
sys.path.insert(0, str(WORK))
import flint  # noqa: E402
from flint import arb  # noqa: E402
import spec_encoder as se  # noqa: E402


def configure_style() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
        "mathtext.fontset": "cm",
        "font.size": 9.0,
        "axes.titlesize": 9.6,
        "axes.labelsize": 9.0,
        "xtick.labelsize": 8.2,
        "ytick.labelsize": 8.2,
        "legend.fontsize": 7.4,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.linewidth": 0.75,
        "grid.linewidth": 0.45,
        "grid.alpha": 0.35,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def exact_decimal(x: arb | Q) -> Decimal:
    """Convert a finite dyadic endpoint without rounding."""
    if isinstance(x, arb):
        q = x.fmpq()
        x = Q(int(q.p), int(q.q))
    with localcontext() as ctx:
        ctx.prec = x.numerator.bit_length() + x.denominator.bit_length()
        ctx.traps[Inexact] = True
        return Decimal(x.numerator) / Decimal(x.denominator)


def figure_json(data: dict) -> str:
    # Emit Decimal fields as JSON numbers without passing through binary floats.
    decimals = {}

    def encode_decimal(x):
        if not isinstance(x, Decimal) or not x.is_finite():
            raise TypeError(x)
        token = f"__decimal_{len(decimals)}__"
        decimals[token] = format(x, "f")
        return token

    result = json.dumps(data, indent=2, default=encode_decimal)
    for token, number in decimals.items():
        result = result.replace(json.dumps(token), number)
    return result + "\n"


def compute_exact_data() -> dict:
    params = se.load_spec()
    box_raw = se.read_json(WORK / "attempt/boxes.json")
    deriv_raw = json.loads((WORK / "attempt/derivatives.json").read_text(encoding="utf-8"))
    receipt_raw = json.loads((WORK / "attempt/receipt.json").read_text(encoding="utf-8"))
    w = se.parse_witness(box_raw, params)

    atoms = w.atoms
    t1 = w.t1
    s0 = w.s0
    t0 = t1 + s0
    sig2 = 2 * t1

    assert len(atoms) == 15
    assert sum(wt for _, wt in atoms) == 1
    assert t1 == Q(8191, 16384) and s0 == Q(1, 16384) and t0 == Q(1, 2)
    assert w.m == 15

    # Panel 1a: Smoothed density g_{t1}(x) on [-9, 9]
    flint.ctx.prec = 128
    s2_ball = se.ball(sig2)
    norm_t1 = (arb.pi() * se.ball(4 * t1)).rsqrt()

    def eval_g_and_curv(x_val: float) -> tuple[float, float]:
        x = arb(x_val)
        ws = [se.ball(wt) * (-(x - se.ball(a)) ** 2 / (2 * s2_ball)).exp() for a, wt in atoms]
        Z = sum(ws)
        g = norm_t1 * Z
        mean = sum(se.ball(a) * wi for (a, _), wi in zip(atoms, ws)) / Z
        var = sum((se.ball(a) - mean) ** 2 * wi for (a, _), wi in zip(atoms, ws)) / Z
        curv = (var - s2_ball) / (s2_ball * s2_ball)
        return float(g.mid()), float(curv.mid())

    x_dens = [round(-9.0 + i * 0.05, 6) for i in range(361)]
    g_dens = [eval_g_and_curv(x)[0] for x in x_dens]

    # Panel 1b: Sampled curvature and all 307 cell bounds R(I)
    x_curv = [round(i * 0.025, 6) for i in range(481)]
    curv_vals = [eval_g_and_curv(x)[1] for x in x_curv]
    assert all(c < 0.0 for c in curv_vals), "Curvature must stay strictly negative on [0, 12]"

    flint.ctx.prec = 128
    s2_128 = se.ball(sig2)
    pos_cells = [(lo, hi) for lo, hi in w.lc_cells if lo >= 0]
    assert len(pos_cells) == 307

    cells_data = []
    max_R_upper = -1e9
    for lo, hi in pos_cells:
        mid = (lo + hi) / 2
        h = (hi - lo) / 2
        base = min((mid - a) ** 2 for a, _ in atoms)
        terms = [
            (se.ball(a - atoms[0][0]), se.ball(wt) * se.ball((base - (mid - a) ** 2) / (4 * t1)).exp())
            for a, wt in atoms
        ]
        Zmid = sum(p for _, p in terms)
        c = (sum(a * p for a, p in terms) / Zmid).mid()
        R_val = arb(0)
        for a_sh, p in terms:
            pi_u = p / Zmid
            d = a_sh - c
            q = d * d - s2_128
            e1 = q * (se.ball(h) * d / s2_128).exp()
            e2 = q * (-se.ball(h) * d / s2_128).exp()
            R_val += pi_u * e1.max(e2)
        ru = float(R_val.upper())
        assert ru < -1e-6, f"Certified cell bound failed on [{lo}, {hi}]: R={ru}"
        max_R_upper = max(max_R_upper, ru)
        ratio = Q(12) / (hi - lo)
        depth = ratio.numerator.bit_length() - 1
        cells_data.append({
            "lo": float(lo),
            "hi": float(hi),
            "depth": depth,
            "R_upper": ru,
        })

    # Panel 2a: Certified enclosures and their midpoint estimates
    signed_derivs = []
    flint.ctx.prec = 64
    for m in range(1, 6):
        w_m = replace(w, m=m)
        fin = se.finite_part(w_m, t0)
        tail = se.gaussian_tail(atoms, t0, m, w.radius)
        Dm = se.ball(math.factorial(m) / (t0 ** m))
        signed_ball = ((-1) ** m) * (fin + arb(0, tail)) * Dm
        assert signed_ball.lower() > 0, f"Order {m} failed positivity"
        signed_derivs.append({
            "m": m,
            "value": exact_decimal(signed_ball.mid()),
            "lower": exact_decimal(signed_ball.lower()),
            "upper": exact_decimal(signed_ball.upper()),
        })

    bounds_map = deriv_raw["inclusive_bounds_by_order"]
    for m in range(6, 16):
        lo_scaled, hi_scaled = bounds_map[str(m)]
        lo_val = Decimal(lo_scaled).scaleb(-6)
        hi_val = Decimal(hi_scaled).scaleb(-6)
        assert lo_val < hi_val
        if m < 15:
            assert lo_val > 0
        else:
            assert hi_val < -20853478613
        signed_derivs.append({
            "m": m,
            "value": (lo_val + hi_val) / 2,
            "lower": lo_val,
            "upper": hi_val,
            "scale": 10**6,
            "lower_scaled": lo_scaled,
            "upper_scaled": hi_scaled,
        })

    cert_bound = Q(receipt_raw["certified_bound"])
    assert cert_bound > 20853478613
    assert abs(abs(Q(signed_derivs[-1]["value"])) - cert_bound) < Q(1, 100)

    # Panel 2b: Mirrored unit-panel integrals for m=15 on [0, 24]
    flint.ctx.prec = 128
    D15_ball = se.ball(math.factorial(15) * (2 ** 15))
    panel_data = []
    cum = arb(0)
    for k in range(24):
        cell_int = se.integrate_cell(atoms, t0, 15, Q(k), Q(k + 1))
        contrib = -2 * D15_ball * cell_int
        cum += contrib
        panel_data.append({
            "k": k,
            "lo": k,
            "hi": k + 1,
            "contrib": float(contrib.mid()),
            "cumulative": float(cum.mid()),
        })

    total_finite = float(cum.mid())
    assert -20853478613.03614 < total_finite < -20853478613.03613, (
        f"Panel sum {total_finite} disagrees with certified finite part"
    )

    return {
        "t1": str(t1),
        "s0": str(s0),
        "t0": str(t0),
        "m": 15,
        "atoms": [{"a": str(a), "a_float": float(a), "w": str(wt), "w_float": float(wt)} for a, wt in atoms],
        "density_grid": {"x": x_dens, "g_t1": g_dens},
        "curvature_grid": {"x": x_curv, "log_g_dd": curv_vals},
        "lc_cells_pos": cells_data,
        "max_R_upper": max_R_upper,
        "signed_derivatives": signed_derivs,
        "m15_panels": panel_data,
        "m15_finite_sum": total_finite,
        "certified_bound_lower": exact_decimal(cert_bound),
    }


def build_fig1(data: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.95), dpi=240)

    # Panel (a): 15-atom base measure mu and smoothed density g_{t1}(x)
    xs = np.array(data["density_grid"]["x"])
    gs = np.array(data["density_grid"]["g_t1"])
    ax1.fill_between(xs, 0.0, gs, color="#dce8f2", alpha=0.65, zorder=1)
    ax1.plot(xs, gs, color="#1b4f72", lw=1.6, label=r"Smoothed density $g_{t_1}(x)$", zorder=3)

    atom_x = np.array([a["a_float"] for a in data["atoms"]])
    atom_w = np.array([a["w_float"] for a in data["atoms"]])
    ax1.vlines(atom_x, 0.0, atom_w, color="#0e7c7b", lw=1.35, alpha=0.9, zorder=4)
    ax1.scatter(atom_x, atom_w, color="#0e7c7b", s=16, edgecolor="white", linewidth=0.4,
                label=r"Base atoms $w_a$ ($15$ points)", zorder=5)

    ax1.set_xlim(-8.6, 8.6)
    ax1.set_ylim(0.0, 0.255)
    ax1.set_xticks([-8, -6, -4, -2, 0, 2, 4, 6, 8])
    ax1.set_yticks([0.0, 0.05, 0.10, 0.15, 0.20, 0.25])
    ax1.set_xlabel(r"$x$")
    ax1.set_ylabel(r"Density $g_{t_1}(x)$ / weight $w_a$")
    ax1.set_title(r"(a) Measure $\mu$ and smoothed density $g_{t_1}$", pad=6)
    ax1.grid(True, axis="y", linestyle=":")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94, edgecolor="#d0d7de")

    # Panel (b): Curvature (log g_{t1})''(x) and certified cell residual R(I) on [0, 12]
    xc = np.array(data["curvature_grid"]["x"])
    yc = np.array(data["curvature_grid"]["log_g_dd"])
    ax2.axhline(0.0, color="#8b1e3f", lw=0.9, linestyle="--", zorder=2)
    ax2.plot(xc, yc, color="#1b4f72", lw=1.4, label=r"Curvature $(\log g_{t_1})^{\prime\prime}(x)$", zorder=3)

    step_x = []
    step_y = []
    for cell in data["lc_cells_pos"]:
        step_x.extend([cell["lo"], cell["hi"]])
        step_y.extend([cell["R_upper"], cell["R_upper"]])
    ax2.plot(step_x, step_y, color="#c0392b", lw=0.95, alpha=0.88,
             label=r"Certified bound $R(I) < -10^{-6}$", zorder=4)

    peaks = []
    for lo, hi in [(0.0, 0.5), (3.0, 4.2), (7.2, 8.4)]:
        indices = np.flatnonzero((lo <= xc) & (xc <= hi))
        peaks.append(indices[np.argmax(yc[indices])])
    ax2.scatter(xc[peaks], yc[peaks], color="#c0392b", s=16, zorder=5, clip_on=False)
    ax2.annotate("3 near-zero peaks\n(307 dyadic cells)",
                 xy=(xc[peaks[-1]], yc[peaks[-1]]), xytext=(9.15, -0.34),
                 fontsize=7.3, color="#7b241c",
                 arrowprops=dict(arrowstyle="->", color="#7b241c", lw=0.75, shrinkA=2, shrinkB=4))

    ax2.set_xlim(0.0, 12.1)
    ax2.set_ylim(-1.12, 0.10)
    ax2.set_xticks([0, 2, 4, 6, 8, 10, 12])
    ax2.set_yticks([-1.0, -0.8, -0.6, -0.4, -0.2, 0.0])
    ax2.set_xlabel(r"$x$ (symmetric; $x \geq 12$ covered by tail test)")
    ax2.set_ylabel(r"$(\log g_{t_1})^{\prime\prime}(x)$ and $R(I)$")
    ax2.set_title(r"(b) Certified strict log-concavity on $[0, 12]$", pad=6)
    ax2.grid(True, axis="y", linestyle=":")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.94, edgecolor="#d0d7de")

    fig.tight_layout(w_pad=1.6)
    fig.savefig(HERE / "fig1.pdf", bbox_inches="tight", pad_inches=0.06, metadata={"CreationDate": None})
    fig.savefig(HERE / "fig1.png", dpi=240, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)


def build_fig2(data: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 3.0), dpi=240)

    # Round the midpoint estimates to plotting precision only here.
    ms = np.array([d["m"] for d in data["signed_derivatives"]])
    vals = np.array([d["value"] for d in data["signed_derivatives"]], dtype=float)
    colors = ["#1b4f72" if v > 0 else "#b02a37" for v in vals]

    ax1.axhline(0.0, color="#333333", lw=0.8, zorder=2)
    ax1.bar(ms, vals, width=0.66, color=colors, edgecolor="none", zorder=3)
    ax1.set_yscale("symlog", linthresh=0.5, linscale=0.4)
    ax1.set_ylim(-3.0e11, 4.5e11)
    ax1.set_xlim(0.3, 15.8)
    ax1.set_xticks([1, 3, 5, 7, 9, 11, 13, 15])
    ax1.set_yticks([-1e10, -1e5, 0, 1e5, 1e10])
    ax1.set_yticklabels([r"$-10^{10}$", r"$-10^{5}$", r"$0$", r"$10^{5}$", r"$10^{10}$"])
    ax1.set_xlabel(r"Derivative order $m$")
    ax1.set_ylabel(r"$(-1)^m H_\nu^{(m)}(s_0)$ (symlog)")
    ax1.set_title(r"(a) Signed derivative estimates ($s_0 = 1/16384$)", pad=6)
    ax1.grid(True, axis="y", linestyle=":")

    ax1.annotate(r"$m = 15$: $-2.085 \times 10^{10}$",
                 xy=(ms[-1], vals[-1]), xytext=(4.2, -3.5e9),
                 fontsize=7.6, color="#8b1e3f",
                 arrowprops=dict(arrowstyle="->", color="#8b1e3f", lw=0.8, shrinkA=2, shrinkB=4))
    ax1.text(1.0, 2.2e9, r"$m = 1,\ldots,14$: all $> 0$", fontsize=7.6, color="#1b4f72")

    # Panel (b): Mirrored unit-panel contributions for m=15 on [0, 12] and cumulative integral
    panels = [p for p in data["m15_panels"] if p["k"] < 12]
    ks = np.array([p["k"] + 0.5 for p in panels])
    contribs = np.array([p["contrib"] / 1e13 for p in panels])
    cums = np.array([p["cumulative"] / 1e13 for p in panels])
    p_colors = ["#2b7a78" if c >= 0 else "#c0392b" for c in contribs]

    ax2.axhline(0.0, color="#333333", lw=0.8, zorder=2)
    ax2.bar(ks, contribs, width=0.78, color=p_colors, alpha=0.74,
            label=r"Unit panel $[k,k+1]$", zorder=3)
    ax2.plot(np.arange(1, 13), cums, color="#111111", lw=1.45, marker="o", ms=3.0,
             label=r"Cumulative $[0,k+1]$", zorder=5)

    ax2.set_xlim(0.0, 12.6)
    ax2.set_ylim(-3.3, 8.4)
    ax2.set_xticks([0, 2, 4, 6, 8, 10, 12])
    ax2.set_yticks([-2, 0, 2, 4, 6, 8])
    ax2.set_xlabel(r"Unit panel $[k, k+1] \subset [0, 12]$")
    ax2.set_ylabel(r"Signed integral ($\times 10^{13}$)")
    ax2.set_title(r"(b) Order-15 cancellation across unit panels", pad=6)
    ax2.grid(True, axis="y", linestyle=":")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#d0d7de", fontsize=7.3)

    ax2.annotate(r"Sum on $[0,12]$: $-2.27\times 10^{10}$" + "\n" + r"($[0,24]$ total: $-2.085\times 10^{10}$)",
                 xy=(12.0, cums[-1]), xytext=(7.25, 2.55),
                 fontsize=7.0, color="#111111",
                 arrowprops=dict(arrowstyle="->", color="#111111", lw=0.75, shrinkA=2, shrinkB=4))

    fig.tight_layout(w_pad=1.6)
    fig.savefig(HERE / "fig2.pdf", bbox_inches="tight", pad_inches=0.06, metadata={"CreationDate": None})
    fig.savefig(HERE / "fig2.png", dpi=240, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)


def main() -> None:
    configure_style()
    data = compute_exact_data()
    (HERE / "figures_data.json").write_text(figure_json(data), encoding="utf-8")

    build_fig1(data)
    build_fig2(data)

    manifest = [
        {
            "id": "fig1",
            "pdf": "figures/fig1.pdf",
            "png": "figures/fig1.png",
            "title": "Base measure, smoothed density, and certified log-concavity margin",
            "caption": (
                "The left panel shows the 15 atoms of mu and the density g_{t_1} at t_1 = 8191/16384. "
                "The right panel shows (log g_{t_1})''(x) on [0, 12] and R(I) < -10^{-6} on all 307 "
                "dyadic intervals. The dots mark the three sampled curvature peaks."
            ),
        },
        {
            "id": "fig2",
            "pdf": "figures/fig2.pdf",
            "png": "figures/fig2.png",
            "title": "Signed entropy derivative estimates and order-15 panel cancellation",
            "caption": (
                "The bars on the left show rounded estimates from certified enclosures of "
                "(-1)^m H_nu^(m)(s_0) at s_0 = 1/16384 on a symmetric log scale. The sign is "
                "positive through m = 14 and negative at m = 15. The right panel shows mirrored "
                "unit-panel contributions and their cumulative sum at order 15. The sum falls from "
                "about 6.1 x 10^13 to -2.27 x 10^10 on [0, 12] and reaches -2.085 x 10^10 over [0, 24]."
            ),
        },
    ]
    (HERE / "figures_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    for item in manifest:
        for key in ("pdf", "png"):
            p = PAPER / item[key]
            assert p.is_file() and p.stat().st_size > 1000, f"Missing or tiny output {p}"
    print(f"Generated {len(manifest)} figures cleanly (max R(I)={data['max_R_upper']:.3e}, m15_finite={data['m15_finite_sum']:.4f}).")


if __name__ == "__main__":
    main()
