"""Check the n=0 figures against the local Lean definitions and proof witnesses.

Use exact rationals for parameters and mpmath intervals for the plotted reals.
No computations or data are imported from the figure generator.
"""
from fractions import Fraction
from hashlib import sha256
import json
import math
from pathlib import Path
import re

from mpmath import iv
from PIL import Image


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DEN = 512
TIMES = [0, DEN // 2, DEN, 3 * DEN // 2]
STEPS = 64


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def check_source(module, *formulas):
    name = module + ".lean"
    source = (ROOT / "lean_src" / name).read_text(encoding="utf-8")
    if module in ("Statement", "Proof"):
        require(source == (ROOT / name).read_text(encoding="utf-8"), f"Conflicting {name}")
    code = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
    code = "".join(code.split())
    for formula in formulas:
        require("".join(formula.split()) in code, f"{name} no longer contains {formula}")


def check_lean():
    check_source("Proof", "theorem solved_positive", "let b := fun n : ℕ => 1 / ((n : ℝ) + 3)",
                 "family_member (b n) (hb n) (hp n)", "⟨P, fun _ => 3,")
    check_source("Statement", "Real.arccos ⟪x.val, y.val⟫",
                 "def reluCov (t : ℝ) : ℝ := (Real.sqrt (1-t^2)+(Real.pi-Real.arccos t)*t)/Real.pi",
                 "def reluDerivCov (t : ℝ) : ℝ := (Real.pi-Real.arccos t)/Real.pi",
                 "| 0 => (t,t) | h+1 => let (q,θ) := kernelRec t h (reluCov q, reluCov q+θ*reluDerivCov q)",
                 "(kernelRec ⟪x.val, y.val⟫ (L-1)).2",
                 "(∀ x ∈ P.plus.points, 1 ≤ f x) ∧ (∀ x ∈ P.minus.points, f x ≤ -1)")
    check_source("Point", "!₂[a*Real.cos t, a*Real.sin t, b*Real.cos (2*t), b*Real.sin (2*t)]")
    check_source("Curve", "point a b (s/v)", "point (-a/v^2) (-4*b/v^2) (s/v)",
                 "let v := Real.sqrt (a^2+4*b^2)", "let T := 3*Real.pi/2", "length := T*v")
    check_source("Geometry", "let a := √(1-b^2)", "![0, π/2, π, 3*π/2]",
                 "point (-a) (-b) t = -point a b t", "cubic (point a b t) = a^2*b",
                 "P.length ≤ 16*π ∧ 0 ≤ P.κ ∧ P.κ ≤ 10", "P.Δ = arccos (1-2*b^2)",
                 "P.cost 2 = ⊤", "P.cost 3 ≤ ENNReal.ofReal (16*π/b)",
                 "fun x => cubic x.val / (a^2*b)")
    check_source("Shallow", "theta 2 a x - theta 2 a y = 2 * ⟪x.val, a.val⟫",
                 "Sum.elim (fun _ => 1) (fun _ => -1)")
    check_source("Deep", "theta 3 x y - (1/(4*Real.pi^2))*⟪x.val,y.val⟫^3).PosSemidef")
    check_source("Cubic", "(x 0 ^ 2 - x 1 ^ 2) * x 2 + 2 * x 0 * x 1 * x 3",
                 "(r : ℝ) ≤ 8 * Real.pi / u ∧ inRKHSBall 3 (fun x : Sphere 4 => cubic x.val / u) r")


def check_parameters(e):
    require(e["n"] == 0 and e["dimension"] == 4 and e["depths"] == [2, 3], "Family member")
    b = Fraction(1, e["n"] + 3)
    a2 = 1 - b*b
    v2 = a2 + 4*b*b
    # Squared norm of the tangential acceleration γ'' + γ in Curve.lean.
    curvature2 = a2*(1 - 1/v2)**2 + b*b*(1 - 4/v2)**2
    u = a2*b
    # The cross-class inner product is b² - a² c - 2 b² c², c = cos(s-t).
    # Its slope is negative on [-1,1], so the maximum occurs at c = -1.
    require(0 < b <= Fraction(1, 3) and a2 > 4*b*b, "Minimum angle hypothesis")
    expected = dict(b=b, a_squared=a2, speed_squared=v2, curvature_squared=curvature2,
                    pair_length_squared_over_pi_squared=9*v2, cos_delta=a2-b*b, u=u,
                    radius_over_pi=8/u, family_bound_over_pi=16/b)
    for key, value in expected.items():
        require(Fraction(e[key]) == value, f"Incorrect {key}")
    require(9*v2 <= 16**2 and 0 <= curvature2 <= 10**2 and 8/u == 27 <= 16/b,
            "Length, curvature or RKHS bound")
    require(e["denominator"] == DEN and e["phase_indices"] == [0, TIMES[-1]]
            and e["angle_indices"] == [0, DEN] and e["times"] == TIMES
            and e["closest_indices"] == [0, DEN] and e["chord_steps"] == STEPS, "Grid")
    require(e["weights"] == [1]*4 + [-1]*4, "Shallow functional")
    require(e["cubic_terms_cijk"] == [[1, 0, 0, 2], [-1, 1, 1, 2], [2, 0, 1, 3]], "Cubic")
    require(e["view_matrix_over_5"] == [[0, 5, 0], [-3, 0, 4], [4, 0, 3]], "View matrix")


def rounded(actual, value, where):
    """The entire interval must lie between the adjacent binary64 midpoints."""
    require(type(actual) in (int, float) and math.isfinite(actual), f"Invalid number at {where}")
    lower = (iv.mpf(math.nextafter(actual, -math.inf)) + actual) / 2
    upper = (iv.mpf(math.nextafter(actual, math.inf)) + actual) / 2
    require(lower < value < upper, f"{where}: {actual} disagrees with {value}")


def row(actual, expected, where):
    require(len(actual) == len(expected), f"Wrong dimension at {where}")
    for i, (x, y) in enumerate(zip(actual, expected)):
        rounded(x, y, f"{where}[{i}]")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def circle(k):
    # Exact quarter turns keep zeros exact and arccos at its endpoints defined.
    if k % (DEN // 2) == 0:
        axes = (1, 0, -1, 0)
        q = k // (DEN // 2)
        return iv.mpf(axes[q % 4]), iv.mpf(axes[(q-1) % 4])
    t = iv.pi*k/DEN
    return iv.cos(t), iv.sin(t)


def point(k):
    c, s = circle(k)
    c2, s2 = circle(2*k)
    a = iv.sqrt(8)/3
    return a*c, a*s, c2/3, s2/3


def view(p):
    x, y, z = (v/(1-p[3]) for v in p[:3])
    return y, (4*z-3*x)/5, (4*x+3*z)/5


def angle(q):
    return iv.atan2(iv.sqrt(1-q*q), q)


def kernels(z):
    q = theta = z
    result = []
    for _ in range(2):
        if q == 1:
            theta = 1 + theta
        elif q == -1:
            q = theta = iv.mpf(0)
        else:
            d = 1 - angle(q)/iv.pi
            q = iv.sqrt(1-q*q)/iv.pi + q*d
            theta = q + theta*d
        result.append(theta)
    return result


def response(products, k):
    shallow = deep = iv.mpf(0)
    for z in products:
        pos, neg = kernels(z), kernels(-z)
        shallow += pos[0] - neg[0]
        deep += pos[1] - neg[1]
    # Shallow.lean reduces the difference to 2z, and the four anchors sum to zero.
    require(0 in shallow, f"Depth-two cancellation at {k}")
    if k % (DEN // 2) == DEN // 4:
        # At the odd quarter-pi phases the four products come in opposite pairs.
        require(0 in deep, f"Depth-three midpoint at {k}")
        deep = iv.mpf(0)
    return deep


def check_curves(data):
    n = TIMES[-1] + 1
    require(len(data["phase"]) == n and len(data["angular"]) == DEN+1, "Grid lengths")
    for key in ("plus", "minus"):
        for field in ("point", "view", "distance", "response2", "response3", "separator"):
            require(len(data[key][field]) == n, f"Wrong length for {key}.{field}")
    anchors = [point(i) for i in TIMES]
    require(all(0 in sum(col) for col in zip(*anchors)), "Unbalanced sample")
    for k, phase in enumerate(data["phase"]):
        t = iv.pi*k/DEN
        rounded(phase, t, f"phase[{k}]")
        if k <= DEN:
            z, _ = circle(k)
            row(data["angular"][k], (t, z, *kernels(z)), f"angular[{k}]")
        p = point(k)
        require(1 in dot(p, p), f"Sphere condition at {k}")
        products = [iv.mpf(1) if k == j else dot(p, anchor) for j, anchor in zip(TIMES, anchors)]
        deep = response(products, k)
        for key, sign in (("plus", 1), ("minus", -1)):
            arc = data[key]
            loc = f"{key}[{k}]"
            x = tuple(sign*v for v in p)
            row(arc["point"][k], x, loc + ".point")
            row(arc["view"][k], view(x), loc + ".view")
            rounded(arc["distance"][k], angle(sign*products[0]), loc + ".distance")
            rounded(arc["response2"][k], 0, loc + ".response2")
            rounded(arc["response3"][k], sign*deep, loc + ".response3")
            cubic = (x[0]**2 - x[1]**2)*x[2] + 2*x[0]*x[1]*x[3]
            require(sign in cubic*27/8, f"Unit margin at {loc}")
            rounded(arc["separator"][k], sign, loc + ".separator")
    distances = data["minus"]["distance"]
    require(min(distances) == distances[DEN], "Closest phase")
    rounded(distances[DEN], angle(iv.mpf(7)/9), "Minimum distance")


def check_geodesic(rows):
    require(len(rows) == STEPS+1, "Geodesic length")
    start, opposite = point(0), point(DEN)
    for j, sample in enumerate(rows):
        r = iv.mpf(j)/STEPS
        chord = [(1-r)*x - r*y for x, y in zip(start, opposite)]
        if 2*j == STEPS:
            chord[2] = iv.mpf(0)  # Endpoints have opposite third coordinates.
        norm = iv.sqrt(dot(chord, chord))
        unit = tuple(v/norm for v in chord)
        row(sample, (*unit, *view(unit)), f"geodesic[{j}]")


def check_files(manifest, raw):
    stamp = "figures_data.json sha256=" + sha256(raw).hexdigest()
    ids = [item["id"] for item in manifest]
    require(ids == ["fig1", "fig2"], "Unexpected figure IDs")
    for item in manifest:
        fid, title = item["id"], item["title"]
        require(title.strip() and item["caption"].strip(), f"Missing title or caption for {fid}")
        for ext in ("pdf", "png"):
            require(item[ext] == f"figures/{fid}.{ext}", f"Incorrect {fid}.{ext} path")
            path = ROOT / item[ext]
            require(path.stat().st_size > 500, f"Empty {path.name}")
            if ext == "pdf":
                pdf = path.read_bytes()
                require(pdf.startswith(b"%PDF-") and pdf.rstrip().endswith(b"%%EOF")
                        and b"/Type /Page " in pdf and stamp.encode() in pdf
                        and f"/Title ({title})".encode() in pdf, f"Invalid or stale {path.name}")
            else:
                with Image.open(path) as png:
                    require(png.format == "PNG" and min(png.size) > 500
                            and all(abs(d-240) < .1 for d in png.info["dpi"])
                            and png.info["Description"] == stamp and png.info["Title"] == title,
                            f"Invalid or stale {path.name}")
                    png.verify()
    return ids


def main():
    iv.dps = 50
    raw = (HERE / "figures_data.json").read_bytes()
    data = json.loads(raw)
    manifest = json.loads((HERE / "figures_manifest.json").read_bytes())
    check_lean()
    check_parameters(data["exact"])
    check_curves(data)
    check_geodesic(data["geodesic"])
    ids = check_files(manifest, raw)
    print(json.dumps({"ok": True, "figure_ids": ids, "checks": [
        "Lean formulas and exact family parameters", "arc lengths, curvature and RKHS bounds",
        "both spherical arcs, projections and distances", "minimum angle and normalized geodesic",
        "depth-two and depth-three kernels and signed responses", "cubic unit margins",
        "manifest, PDF and 240-DPI PNG data stamps"]}))


if __name__ == "__main__":
    main()
