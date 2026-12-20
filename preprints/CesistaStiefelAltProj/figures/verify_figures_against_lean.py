"""Check the saved figure data by applying the Lean matrix definitions directly."""

from hashlib import sha256
import json
from pathlib import Path
import re

import numpy as np
from PIL import Image


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TOL = 2e-13


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def close(value, expected, name):
    np.testing.assert_allclose(value, expected, rtol=TOL, atol=TOL,
                               equal_nan=False, err_msg=name)


def source(name):
    path = ROOT / "lean_src" / name
    text = path.read_text(encoding="utf-8")
    if (ROOT / name).exists():
        require(text == (ROOT / name).read_text(encoding="utf-8"),
                f"Conflicting copies of {name}")
    return " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S).split())


def check_lean():
    statement = source("Statement.lean")
    proof = source("Proof.lean")
    descent = source("Descent.lean")
    for formula in (
        "{X | Xᵀ * X = 1}", "{A | Wᵀ * A + Aᵀ * W = 0}",
        "A - (1 / 2 : ℝ) • (W * (Wᵀ * A + Aᵀ * W))",
        "X * (CFC.sqrt (Xᵀ * X))⁻¹",
        "(fun A => msign (tangentProj W A))^[k] A₀",
        "0 < m → 0 < n → 2 * n ≤ m",
        "∀ W ∈ stiefel m n, ∀ A₀ ∈ stiefel m n",
        "(∀ k : ℕ, (tangentProj W (iterate W A₀ k)).rank = n)",
        "∃ L ∈ stiefel m n ∩ tangentSpace W, Tendsto (iterate W A₀) atTop (𝓝 L)",
    ):
        require(formula in statement, f"Unexpected Statement.lean formula: {formula}")
    for formula in (
        "theorem orbit_bounds", "let ρ := ‖A₀ - tangentProj W A₀‖",
        "⟨ha, 1-ρ, sub_pos.mpr hp", "H ≤ (2:ℝ) • (1 : Mat n n)",
        "(hh.isHermitian.eigenvalues i - 1)^3 ≤ 4 * ((a (k+1) - a k)ᵀ * (a (k+1) - a k)).trace",
        "theorem solved_positive : TargetConjecture", "exact sufficient_decrease W A B H δ",
    ):
        require(formula in proof, f"Unexpected Proof.lean formula: {formula}")
    require("trace ((A - tangentProj W A)ᵀ * (A - tangentProj W A))" in descent
            and "δ * (Matrix.trace ((B-A)ᵀ * (B-A))) ≤ energy W A - energy W B" in descent,
            "Unexpected energy or decrease formula in Descent.lean")


def check_data(data):
    k_values = data["k"]
    require(k_values == list(range(33)), "Expected steps 0 through 32")
    for field in ("Y", "energy_drop", "step_lower_bound"):
        require(len(data[field]) == len(k_values), f"Wrong number of values in {field}")
    require(len(data["A"]) == len(k_values) + 1, "Missing or extra iterates")
    arc = data["arc_abc"]
    require(len(arc) == 129, "Incomplete unit arc")
    for i, (a, b, c) in enumerate(arc):
        require(c > 0 and min(a, b) >= 0 and a*a + b*b == c*c
                and 128*a == i*(b+c), f"Invalid unit arc point {i}")

    w = np.array(data["W"], dtype=float)
    a = np.array(data["A0"], dtype=float)
    m, n = w.shape
    require(0 < n and 2*n <= m, "TargetConjecture dimensions")
    e = np.eye(4)
    close(w, e[:, :2], "W")
    close(a, e[:, 1:3], "A0")
    close(w.T @ w, np.eye(n), "Stiefel base")
    plane = np.column_stack((-e[:, 0], e[:, 2]))

    def project(x):
        return x - w @ (w.T @ x + x.T @ w) / 2

    rho = np.linalg.norm(a - project(a), ord=2)
    delta = 1 - rho
    require(delta > 0, "Initial protection")
    close(data["delta"], delta, "Uniform lower bound")
    close(delta, .5, "Displayed delta")
    for k in k_values:
        close(a.T @ a, np.eye(n), f"Stiefel iterate {k}")
        close(a[:, 0], e[:, 1], f"First column {k}")
        close(plane @ data["A"][k], a[:, 1], f"Second column {k}")
        y = project(a)
        close(w.T @ y + y.T @ w, np.zeros((n, n)), f"Tangency {k}")
        close(plane @ data["Y"][k], y[:, 1], f"Projected column {k}")
        # For full rank Y = U Σ Vᵀ, Y (sqrt(YᵀY))⁻¹ = U Vᵀ.
        u, sigma, vt = np.linalg.svd(y, full_matrices=False)
        require(sigma.min() >= delta - TOL and sigma.max() <= 2 + TOL,
                f"Full rank and orbit_bounds at {k}")
        b = u @ vt
        h = (vt.T * sigma) @ vt
        close(b @ h, y, f"Polar factorization {k}")
        d = b - a
        step_sq = np.trace(d.T @ d)
        require(np.all((sigma - 1)**3 <= 4*step_sq + TOL), f"Polar excess {k}")
        residual = a - y
        following = b - project(b)
        drop = np.trace(residual.T @ residual) - np.trace(following.T @ following)
        close(data["energy_drop"][k], drop, f"Energy drop {k}")
        close(data["step_lower_bound"][k], delta * step_sq, f"Step bound {k}")
        require(drop > delta * step_sq > 0, f"Strict decrease in this example at {k}")
        a = b

    close(a[:, 1], plane @ data["A"][-1], "Last polar update")
    # In this family x'²=(1+x)/(5-3x). Factoring the numerator of x'²-x²
    # gives (1-x)²(1+3x), positive up to the unique fixed point in [0,1].
    close(data["limit"], [1, 0], "Limiting coordinates")
    limit = np.column_stack((e[:, 1], plane @ data["limit"]))
    close(limit.T @ limit, np.eye(n), "Stiefel limit")
    close(project(limit), limit, "Tangent limit")


def check_outputs(manifest, data):
    item, = manifest
    require(item["id"] == "fig1" and item["title"].strip() and item["caption"].strip(),
            "Incomplete manifest")
    for ext in ("pdf", "png"):
        require(item[ext] == f"figures/fig1.{ext}", f"Wrong {ext} path")
        path = ROOT / item[ext]
        raw = path.read_bytes()
        require(len(raw) > 500 and sha256(raw).hexdigest() == data["sha256"][ext],
                f"Missing or changed output {path.name}")
        if ext == "pdf":
            require(raw.startswith(b"%PDF-") and raw.rstrip().endswith(b"%%EOF")
                    and b"/Type /Page " in raw, "Invalid PDF")
        else:
            with Image.open(path) as image:
                require(image.format == "PNG" and min(image.size) > 500
                        and all(abs(v - 240) < .1 for v in image.info["dpi"]),
                        "Expected 240-DPI PNG")
                image.verify()


def main():
    manifest = json.loads((HERE / "figures_manifest.json").read_text(encoding="utf-8"))
    data = json.loads((HERE / "figures_data.json").read_text(encoding="utf-8"))
    check_lean()
    check_data(data)
    check_outputs(manifest, data)
    print(json.dumps({"ok": True, "figure_ids": [item["id"] for item in manifest],
                      "checks": ["Lean definitions and bounds", "unit arc and Stiefel inputs",
                                 "33 tangent projections and full-rank polar steps",
                                 "spectral bounds and polar excess", "energy decrease",
                                 "feasible limit", "manifest, PDF and 240-DPI PNG"]}))


if __name__ == "__main__":
    main()
