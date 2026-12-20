#!/usr/bin/env python3
"""Check the exported plots against the Lean interval model without rerunning the renderer.

The figures specialize the theorem to symmetric means and outer priors.
Use rational enclosures for Gaussian integrals and threshold crossings so
we can check even the last digit of a root bracket independently of SciPy.
"""
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
HALF, THIRD = F(1, 2), F(1, 3)
SCALE = 10**60


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def declarations(name):
    """Read unindented declarations in this Lean source tree, ignoring comments."""
    src = (HERE.parent / "lean_src" / name).read_text(encoding="utf-8")
    if name in ("Statement.lean", "Proof.lean"):
        frozen = (HERE.parent / name).read_text(encoding="utf-8")
        require(frozen == src, f"Conflicting copies of {name}")
        src = frozen
    code = re.sub(r"/-.*?-/|--[^\n]*", "", src, flags=re.S)
    result = {}
    for block in re.split(r"\n(?=\S)", code):
        match = re.match(r"(?:private )?(abbrev|def|inductive|theorem|lemma) (\w+)\b", block)
        if match:
            key = match[2]
            require(key not in result, f"Ambiguous declaration {key}")
            result[key] = " ".join(block.split())
    return result


def body(module, key):
    header, sep, expr = module[key].partition(" := ")
    require(sep and header.startswith(("abbrev ", "def ")), f"Missing definition {key}")
    return expr


def check_model(model):
    st = declarations("Statement.lean")
    require(body(st, "Point") == "EuclideanSpace ℝ (Fin p)", "Euclidean space")
    labels = re.findall(r"\| (\w+)", st["Label"])
    require(labels == model["labels"] == ["neg", "zero", "pos"], "Label order")
    require(body(st, "errorEvent") == "{x | ∃ δ : Point p, ‖δ‖ ≤ ε ∧ f (x + δ) ≠ y}",
            "Closed perturbation ball")
    risk_law = body(st, "robustRisk")
    variances = list(map(int, re.findall(r" (\d+)\).real", risk_law)))
    require(variances == [model["variance"]]*3 == [1]*3 and risk_law ==
            "πNeg * (multivariateGaussian (lamNeg • μ) 1).real (errorEvent ε f .neg) + "
            "πZero * (multivariateGaussian (0 : Point p) 1).real (errorEvent ε f .zero) + "
            "πPos * (multivariateGaussian (lamPos • μ) 1).real (errorEvent ε f .pos)",
            "Three weighted unit-covariance Gaussian errors")
    require(body(st, "intervalClassifier") ==
            "let t : EReal := ⟪μ, x⟫ if cPos < t then .pos else if t < cNeg then .neg else .zero"
            and "Measurable (intervalClassifier μ cNeg cPos)" in st["measurable_intervalClassifier"],
            "Interval classifier and endpoint ownership")
    coefficients = re.fullmatch(
        r"if u = 0 then ⊥ else if v = 0 then ⊤ else "
        r"\(\(a \+ b\) / (\d+) \+ Real.log \(u / v\) / \(b - a - (\d+) \* ε\) : ℝ\)",
        body(st, "binaryThreshold"))
    require(coefficients and tuple(map(int, coefficients.groups())) == (2, 2),
            "Midpoint, log odds, radius coefficient and infinite thresholds")
    require(body(st, "optimalThresholds") ==
            "let c := binaryThreshold lamNeg lamPos πNeg πPos ε "
            "let lo := binaryThreshold lamNeg 0 πNeg πZero ε "
            "let hi := binaryThreshold 0 lamPos πZero πPos ε "
            "let risk := robustRisk μ lamNeg lamPos πNeg πZero πPos ε "
            "if lo ≤ hi ∧ risk (intervalClassifier μ lo hi) < risk (intervalClassifier μ c c) "
            "then (lo, hi) else (c, c)", "Ordered candidates and strict selection")
    require(body(st, "TargetConjecture") ==
            "∀ (p : ℕ) (μ : Point p) (lamNeg lamPos πNeg πZero πPos ε : ℝ), "
            "‖μ‖ = 1 → lamNeg < 0 → 0 < lamPos → "
            "0 ≤ πNeg → 0 ≤ πZero → 0 ≤ πPos → πNeg + πZero + πPos = 1 → "
            "0 < ε → ε < min |lamPos| |lamNeg| / 2 → "
            "let c := optimalThresholds μ lamNeg lamPos πNeg πZero πPos ε "
            "let risk := robustRisk μ lamNeg lamPos πNeg πZero πPos ε "
            "∀ f : Point p → Label, Measurable f → risk (intervalClassifier μ c.1 c.2) ≤ risk f",
            "Target hypotheses and global risk conclusion")

    binary = declarations("Binary.lean")
    lower = "{t : ℝ | ((t + ε : ℝ) : EReal) < l}"
    upper = "{t : ℝ | h < ((t - ε : ℝ) : EReal)}"
    center = "({t : ℝ | l ≤ ((t - ε : ℝ) : EReal)} ∩ {t : ℝ | ((t + ε : ℝ) : EReal) ≤ h})"
    require(body(binary, "leftMass") == "u * (gaussianReal a 1).real " + lower.replace("< l", "< c")
            and body(binary, "rightMass") == "v * (gaussianReal b 1).real " + upper.replace("h <", "c <")
            and body(binary, "intervalMass") ==
            "leftMass a u ε l + max 0 (rightMass 0 v ε l + leftMass 0 v ε h - v) + rightMass b w ε h",
            "Binary.intervalMass")
    require("Real.log u + (Real.log (Real.sqrt (2 * Real.pi))⁻¹ + (-(t - a) ^ 2 / 2))"
            in binary["log_weighted_gaussian"], "Unit Gaussian density")
    interval = declarations("Interval.lean")
    for label, safe in zip(labels, [lower, center, upper], strict=True):
        require(f"errorEvent ε (intervalClassifier μ l h) .{label} = (fun x => ⟪μ, x⟫) ⁻¹' {safe}ᶜ"
                in interval["error_" + label], f"Interval.error_{label}")
    require("1 - robustRisk μ neg pos u v w ε (intervalClassifier μ l h) = "
            "leftMass neg u ε l + max 0 (rightMass 0 v ε l + leftMass 0 v ε h - v) + rightMass pos w ε h"
            in interval["accuracy"], "Interval.accuracy")
    require("MeasurePreserving (fun x => ⟪μ, x⟫) (multivariateGaussian (a • μ) 1) (gaussianReal a 1)"
            in declarations("Fibers.lean")["measurePreserving_projection"], "Gaussian projection")
    proof = declarations("Proof.lean")
    bound = proof["intervalMass_le_selected"]
    require("(hμ : ‖μ‖ = 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1) "
            "(he : 0 < ε) (ha : 2 * ε < -a) (hb : 2 * ε < b) {l h : EReal} (hlh : l ≤ h) : "
            "let cuts := optimalThresholds μ a b u v w ε intervalMass a b u v w ε l h ≤ "
            "1 - robustRisk μ a b u v w ε (intervalClassifier μ cuts.1 cuts.2) := by" in bound
            and "Interval.accuracy hμ he.le hxy hv hs" in bound
            and "lo ≤ hi ∧ risk lo hi < risk c c" in bound
            and "intervalMass_le_candidates hu hv hw he.le ha hb hlh" in bound,
            "Proof of the candidate comparison")
    solved = proof["solved_positive"]
    require(solved.startswith("theorem solved_positive : RobeyThreeClassInterval.TargetConjecture := by")
            and "one_sub_robustRisk_le_of_fiber_bound hμ hs f" in solved
            and "hm.trans (intervalMass_le_selected hμ hu hv hw hs he" in solved,
            "Proof of global optimality")
    mu = list(map(F, model["mu"]))
    require(model["p"] == len(mu) == 2 and mu == [F(3, 5), F(4, 5)]
            and sum(x*x for x in mu) == 1, "Unit projection")
    require(model["means"] == [-3, 0, 3], "Symmetric instance of the signed means")


def normalizer():
    # Machin's identity and consecutive alternating sums for arctan(1/q).
    def atan(q, n):
        return sum(F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(n))

    lower = 16*atan(5, 48) - 4*atan(239, 49)
    upper = 16*atan(5, 49) - 4*atan(239, 48)
    lo = isqrt(SCALE**2 // (2*upper))
    hi = isqrt(SCALE**2 // (2*lower)) + 1
    return F(lo, SCALE), F(hi, SCALE)


NORM = normalizer()


@cache
def series(z, integrate=False):
    """Bound exp(-z), or its integral with z replaced by z*t² for t in [0,1]."""
    require(0 <= z <= 41, "Gaussian argument outside the figure domain")
    # Enclose each unsigned z^n/n! in units of 1/SCALE, rounding outwards.
    a, b = z.numerator, z.denominator
    low = high = term_lo = term_hi = SCALE
    n = 0
    while True:
        n += 1
        term_lo = term_lo*a // (n*b)
        term_hi = -(-term_hi*a // (n*b))
        if n*b > a and term_hi <= 2:
            # From here the alternating tail is bounded by its first term.
            return F(low-term_hi, SCALE), F(high+term_hi, SCALE)
        divisor = 2*n+1 if integrate else 1
        if n % 2:
            low += -term_hi // divisor
            high -= term_lo // divisor
        else:
            low += term_lo // divisor
            high -= -term_hi // divisor


@cache
def cdf(x):
    lower, upper = series(x*x/2, integrate=True)
    a, b = x*NORM[0]*lower, x*NORM[1]*upper
    return HALF + min(a, b), HALF + max(a, b)


def rounded(value, bounds, label):
    lo, hi = bounds
    require(type(value) is float and float(lo) == value == float(hi), f"Wrong {label}")


def boundary(e, s):
    # Invert binaryThreshold at hi = e+s, lo = -hi. The ratio r is
    # πZero/πPos. The common cut is 0 by symmetry.
    h = e+s
    exponent = (3-2*e)*(h-F(3, 2))
    r = series(abs(exponent))
    if exponent > 0:
        r = 1/r[1], 1/r[0]
    q = tuple(v/(2+v) for v in r)
    outer, middle, common = cdf(3-e-h), cdf(s), cdf(3-e)
    # (R_common - R_pair)/(1-q) has derivative (3-2e)*r*(Φ(s)-1/2)
    # in s, strictly positive for s > 0. For h <= e no middle mass survives.
    gap = tuple(outer[i] + r[i]*(middle[i]-HALF) - common[1-i] for i in (0, 1))
    risk = tuple(1-(1-q[i])*common[1-i] for i in (0, 1))
    return gap, q, risk


def equal_masses(e, h):
    # At equal priors binaryThreshold gives h=3/2 or h=0. The negative
    # and positive correct masses coincide, and the middle mass is clipped.
    side = tuple(p/3 for p in cdf(3-e-h))
    middle = tuple(max(0, 2*p-1)*THIRD for p in cdf(h-e))
    return side, middle, side


def risk(e, h):
    masses = equal_masses(e, h)
    return tuple(1-sum(m[i] for m in masses) for i in (1, 0))


def check_phase(phase):
    rows = phase["rows"]
    den = phase["root_den"]
    require(phase["epsilon_den"] == 400 and den == 10**32 and
            phase["prior_range"] == ["0", "3/5"] and phase["slice_prior"] == "1/3",
            "Phase parameters")
    require([r["k"] for r in rows] == [*range(20, 341), None, *range(341, 581)],
            "Radius grid or missing equal-prior crossing")
    for i, row in enumerate(rows):
        k, n = row["k"], row["root_floor"]
        require(type(n) is int, f"Row {i} root numerator")
        a, b = F(n, den), F(n+1, den)
        if k is None:
            require(F(340, 400) < a < b < F(341, 400), "Crossing location")
            e, end = a, b
            q = THIRD, THIRD
            h = F(3, 2), F(3, 2)
            tie = risk(a, 0)[0], risk(b, 0)[1]
        else:
            e = end = F(k, 400)
            require(0 < e < F(3, 2) and 0 < a < b < 7, f"Row {i} radius or ordered cuts")
            left, right = boundary(e, a), boundary(e, b)
            require(left[0][1] < 0 < right[0][0], f"Row {i} fails to bracket risk equality")
            q = left[1][0], right[1][1]
            h = e+a, e+b
            tie = left[2][0], right[2][1]
        require(0 < q[0] <= q[1] < F(3, 5) and h[0] > end, f"Row {i} prior or safe width")

        # Both risks increase with epsilon. Use both ends at the inserted
        # crossing, where the strict comparison in optimalThresholds fails.
        c0, c1 = risk(e, 0), risk(end, 0)
        p0, p1 = risk(e, F(3, 2)), risk(end, F(3, 2))
        if k is None:
            require(p0[1] < c0[0] and c1[1] < p1[0], "Equal-prior crossing bracket")
            selected = "common"
        elif p0[1] < c0[0]:
            require(q[1] < THIRD, f"Row {i} pair region")
            selected = "pair"
        else:
            require(c0[1] < p0[0] and THIRD < q[0], f"Row {i} common region")
            selected = "common"
        require(row["selected"] == selected, f"Row {i} optimalThresholds")
        for key, bounds in (("epsilon", (e, end)), ("tie_prior", q), ("tie_hi", h),
                            ("tie_risk", tie), ("common_risk", (c0[0], c1[1])),
                            ("pair_risk", (p0[0], p1[1]))):
            rounded(row[key], bounds, f"row {i} {key}")


def check_densities(grid):
    require(grid["t_den"] == 80 and grid["columns"] == ["t", "neg", "zero", "pos"]
            and len(grid["rows"]) == 961, "Density mesh")
    for j, (t, *ys) in enumerate(grid["rows"], -480):
        x = F(j, 80)
        rounded(t, (x, x), f"density abscissa {j}")
        for mean, y in zip((-3, 0, 3), ys, strict=True):
            exp = series((x-mean)**2/2)
            bounds = tuple(NORM[i]*exp[i]/3 for i in (0, 1))
            rounded(y, bounds, f"weighted density at {x}, mean {mean}")


def check_examples(examples, rows):
    for ex, (label, k) in zip(examples, [("A", 200), ("B", 400)], strict=True):
        i = next(i for i, r in enumerate(rows) if r["k"] == k)
        row = rows[i]
        require(ex["name"] == label and ex["row"] == i and ex["epsilon"] == row["epsilon"]
                and ex["rule"] == row["selected"] and ex["risk"] == row[row["selected"]+"_risk"],
                f"Example {label} phase marker")
        e = F(k, 400)
        h = F(3, 2) if row["selected"] == "pair" else F(0)
        require(ex["cuts"] == [-h, h], f"Example {label} cuts")
        for mass, bounds in zip(ex["masses"], equal_masses(e, h), strict=True):
            rounded(mass, bounds, f"example {label} class mass")
        for key, delta in (("decision", 0), ("safe", e)):
            center = [delta-h, h-delta, True, True] if delta <= h else []
            expected = [[None, -h-delta, False, False], center, [h+delta, None, False, False]]
            require(ex[key] == expected, f"Example {label} {key} bounds or endpoint inclusion")


def check_files(manifest, hashes, star):
    ids = [entry["id"] for entry in manifest]
    require(ids == ["fig1", "fig2"], "Manifest IDs")
    require(f"{star:.5f}" in manifest[0]["caption"], "Caption crossing")
    for entry in manifest:
        require(entry["title"].strip() and entry["caption"].strip(), "Missing title or caption")
        for ext, header in (("pdf", b"%PDF-"), ("png", b"\x89PNG\r\n\x1a\n")):
            name = f"{entry['id']}.{ext}"
            require(entry[ext] == f"figures/{name}", f"Manifest path for {name}")
            raw = (HERE / name).read_bytes()
            require(raw.startswith(header) and sha256(raw).hexdigest() == hashes[name],
                    f"Invalid or stale {name}")
    return ids


def main():
    checks = []
    try:
        data = json.loads((HERE / "figures_data.json").read_text(encoding="utf-8"))
        manifest = json.loads((HERE / "figures_manifest.json").read_text(encoding="utf-8"))
        check_model(data["model"])
        checks.append("Lean hypotheses, projection, intervalMass and optimalThresholds")
        check_phase(data["phase"])
        checks.append("All phase brackets, priors, thresholds, risks and common-cut tie rule")
        check_densities(data["densities"])
        checks.append("All three weighted Gaussian curves")
        rows = data["phase"]["rows"]
        check_examples(data["examples"], rows)
        checks.append("Example markers, cuts, decision and robust intervals, class masses")
        star = next(row["epsilon"] for row in rows if row["k"] is None)
        ids = check_files(manifest, data["artifacts"], star)
        checks.append("Manifest, PDF and PNG signatures and checksums")
    except Exception as exc:
        print(json.dumps({"ok": False, "checks": checks, "error": f"{type(exc).__name__}: {exc}"}))
        return 1
    print(json.dumps({"ok": True, "checks": checks, "figure_ids": ids}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
