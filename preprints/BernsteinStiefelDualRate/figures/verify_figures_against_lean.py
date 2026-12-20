"""Check fig1 independently by differentiating the matrix gradient in Polar.lean."""

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import re

import numpy as np
from PIL import Image


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def require(test, message):
    if not test:
        raise AssertionError(message)


def check_source(name, formulas):
    source = (ROOT / "lean_src" / name).read_text(encoding="utf-8")
    if (ROOT / name).exists():
        require(source == (ROOT / name).read_text(encoding="utf-8"), f"Conflicting {name}")
    source = " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S).split())
    for formula in formulas:
        require(formula in source, f"Unexpected {name} definition or bound: {formula}")


def check_lean():
    check_source("Statement.lean", [
        "1 ≤ n ∧ Aᵀ = -A ∧ B.PosDef",
        "let X := A + (2 : ℝ) • entries Z (CFC.sqrt (Xᵀ * X + B)).trace",
        "Real.sqrt (sInf (spectrum ℝ B))", "Real.sqrt (sSup (spectrum ℝ B))",
        "def smoothness (B : Mat n n) : ℝ := 4 / sigma B",
        "fderiv ℝ (gradient (objective A B)) Z",
        "4 * σ ^ 3 / (β * (Real.sqrt (σ ^ 2 + a ^ 2)) ^ 3)",
        "IsLeast {c : ℝ | ∃ H : SymMat n, ‖H‖ = 1 ∧ c = ⟪H, hessian A B Z H⟫} μ",
        "0 < α → α < 2 / smoothness B",
        "let ρ := ‖ContinuousLinearMap.id ℝ (SymMat n) - α • hessian A B Z‖",
        "let q := max |1 - α * μ| |1 - α * smoothness B| ρ ≤ q ∧ q < 1",
    ])
    check_source("Polar.lean", [
        "entries (symSum M) = M + Mᵀ", "CFC.sqrt ((arg A Z)ᵀ * arg A Z + B)",
        "symSum (arg A Z * (rad A B Z)⁻¹)",
        "HasGradientAt (objective A B) (gradForm A B Z) Z",
    ])
    check_source("Proof.lean", [
        "curvatureBound (sigma B) (beta B) (opNorm A) * ‖H‖ ^ 2 ≤ ⟪H, hessian A B Z H⟫",
        "curvatureBound (sigma B) (beta B) (opNorm A) = 4 * r ^ 2 / (beta B / r)",
        "theorem positive_curvature : PositiveCurvature",
    ])


def check_spectrum(data):
    I = np.eye(2, dtype=object)
    J, B, Z = (np.array(data[key], dtype=object) for key in ("J", "B", "Z"))
    require(np.array_equal(B, I) and np.array_equal(Z, 0*I), "Expected B=I and Z=0")
    require(np.array_equal(J.T, -J) and np.array_equal(J.T @ J, I), "Invalid skew generator")
    # Orthogonal Frobenius basis for Sym(2), each of squared norm two.
    basis = [np.diag([1, -1]).astype(object), np.array([[0, 1], [1, 0]], dtype=object), I]
    rows = data["spectrum"]
    require(len(rows) == 241 and F(data["rate_a"]) == F(3, 4), "Wrong spectrum grid or slice")
    spectra = {}
    for i, row in enumerate(rows):
        a, s, mu, largest = (F(row[k]) for k in ("a", "s", "mu", "lambda_max"))
        require(a >= 0 and s > 0 and a/(s+1) == F(i, 360), f"Grid point {i}")
        A = a*J
        X = A + 2*Z
        require(np.array_equal(X.T @ X + B, s*s*I), f"Positive square root at {a}")
        K = X / s
        require(np.array_equal(K + K.T, 0*I), f"Stationarity at {a}")
        # By convexity, stationarity makes Z a minimizer. Differentiate R²=XᵀX+B
        # at R=sI, then K=XR⁻¹ and gradForm=K+Kᵀ, all in rational arithmetic.
        eigenvalues = []
        for H in basis:
            dR = (H.T @ X + X.T @ H) / s
            dK = (2*H - K @ dR) / s
            image = dK + dK.T
            eigenvalue = np.trace(H.T @ image) / 2
            require(np.array_equal(image, eigenvalue*H), f"Hessian direction at {a}")
            eigenvalues.append(eigenvalue)
        # B=I gives sigma=beta=1. Use the equivalent r-form from Proof.lean.
        r = 1/s
        require(0 < 4*r**2/(1/r) == mu == min(eigenvalues)
                and max(eigenvalues) == largest <= 4, f"Hessian bounds at {a}")
        spectra[a] = eigenvalues
    return spectra[F(data["rate_a"])]


def check_rates(data, spectrum):
    L = F(data["smoothness"])
    require(L == 4, "smoothness for B=I")
    mu = min(spectrum)
    # The two maxima of affine functions can turn only at these intersections.
    knots = [0, 2/(mu+L), 2/(mu+max(spectrum)), 2/L]
    require([F(row["alpha"]) for row in data["rates"]] == knots, "Rate vertices")
    for row in data["rates"]:
        alpha, rho, q = (F(row[k]) for k in ("alpha", "rho", "q"))
        require(rho == max(abs(1-alpha*v) for v in spectrum), f"Step norm at {alpha}")
        require(q == max(abs(1-alpha*mu), abs(1-alpha*L)), f"Rate bound at {alpha}")
        require(rho <= q and (q < 1 if 0 < alpha < 2/L else q == 1),
                f"Contraction or endpoint limit at {alpha}")


def check_outputs(manifest, data):
    item, = manifest
    require(item["id"] == "fig1" and item["title"].strip() and item["caption"].strip(),
            "Incomplete manifest")
    for ext in ("pdf", "png"):
        require(item[ext] == f"figures/fig1.{ext}", f"Wrong {ext} path")
        path = ROOT / item[ext]
        raw = path.read_bytes()
        require(len(raw) > 500 and sha256(raw).hexdigest() == data["sha256"][ext],
                f"Missing or changed {path.name}")
        if ext == "pdf":
            require(raw.startswith(b"%PDF-") and raw.rstrip().endswith(b"%%EOF")
                    and b"/Type /Page " in raw, "Invalid PDF")
        else:
            with Image.open(path) as png:
                require(png.format == "PNG" and min(png.size) > 500
                        and all(abs(d-240) < .1 for d in png.info["dpi"]), "Expected 240-DPI PNG")
                png.verify()


def main():
    manifest = json.loads((HERE / "figures_manifest.json").read_text(encoding="utf-8"))
    data = json.loads((HERE / "figures_data.json").read_text(encoding="utf-8"))
    check_lean()
    check_rates(data, check_spectrum(data))
    check_outputs(manifest, data)
    print(json.dumps({"ok": True, "figure_ids": [item["id"] for item in manifest],
                      "checks": ["Lean formulas and bounds", "admissibility and stationarity",
                                 "241 exact Hessian spectra and curvature bounds",
                                 "local step norms, rate bounds and endpoint limits",
                                 "manifest, PDF and 240-DPI PNG"]}))


if __name__ == "__main__":
    main()
