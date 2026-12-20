"""Audit the saved figures against the planar counterexample, without regenerating them."""
from fractions import Fraction as F
from hashlib import sha256
from io import BytesIO
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess

from PIL import Image
from make_figures import Q  # Exact scalar arithmetic only. No clipping or dataset helpers.


HERE = Path(__file__).resolve().parent
ZERO, ONE, ROOT = Q(), Q(F(1)), Q(b=F(1))
ORIGIN = (ZERO, ZERO)


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def lean(name):
    path = HERE.parent / name
    source = path.read_text(encoding="utf-8")
    copy = HERE.parent / "lean_src" / name
    if copy.exists():
        require(source == copy.read_text(encoding="utf-8"), f"Conflicting copies of {name}")
    return " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S).split())


def numbers(source, pattern):
    match = re.search(pattern, source)
    require(match, f"Missing Lean formula {pattern}")
    return tuple(map(int, match.groups()))


def point(value):
    (a, b), (c, d) = value
    return Q(F(a), F(b)), Q(F(c), F(d))


def sub(u, v):
    return u[0]-v[0], u[1]-v[1]


def scale(s, v):
    return s*v[0], s*v[1]


def dot(u, v):
    return u[0]*v[0] + u[1]*v[1]


def check_model(model, proof):
    statement = lean("Statement.lean")
    for formula in (
        "let θ := 2 * Real.pi * (k.val : ℝ) / 3",
        "μ • (EuclideanSpace.single (Fin.castLE hp 0) (Real.cos θ) + "
        "EuclideanSpace.single (Fin.castLE hp 1) (Real.sin θ))",
        "multivariateGaussian (classMean hp μ k) 1",
        "let d := fun k => dist x (classMean hp μ k) "
        "if d 0 ≤ d 1 ∧ d 0 ≤ d 2 then 0 else if d 1 ≤ d 2 then 1 else 2",
        "∃ δ : Point p, ‖δ‖ ≤ ε ∧ f (x + δ) ≠ k",
        "(1 / 3 : ℝ) * ∑ k : Fin 3, (classLaw hp μ k).real (errorEvent ε f k)",
    ):
        require(formula in statement, f"Unexpected Statement.lean formula {formula}")
    p, mu, eps, label, num, den = numbers(
        proof, r"theorem explicit_risk_gap : robustRisk \(p := (\d+)\) le_rfl (\d+) (\d+) "
        r"\(fun _ => (\d+)\) \+ (\d+) / (\d+) ≤ "
        r"robustRisk \(p := \1\) le_rfl \2 \3 \(nearestMean le_rfl \2\)")
    require((p, mu, eps) == (model["p"], F(model["mu"]), F(model["epsilon"])) == (2, 1, 5),
            "Planar counterexample parameters")
    require(model["prior"] == ["1/3"]*3 and model["covariance"] == [[1, 0], [0, 1]],
            "Class prior and covariance")
    means = list(map(point, model["means"]))
    half = Q(F(1, 2))
    require(means == [(ONE, ZERO), (ZERO-half, ROOT*half), (ZERO-half, ZERO-ROOT*half)],
            "classMean at angles 0, 2π/3 and 4π/3")
    require(model["triangle"] == [[0, 1], [1, 2], [2, 0]], "Triangle edges")
    for i, j in model["triangle"]:
        d = sub(means[i], means[j])
        require(dot(means[i], means[i]) == ONE and dot(d, d) == Q(F(3)), "Triangle metric")
    return means, eps, label, F(num, den)


def check_panel(panel, means, budget, extent, tick):
    require(F(panel["budget"]) == budget and F(panel["extent"]) == extent and
            panel["ticks"] == [tick*i for i in range(-2, 3)], "Panel scale or budget")
    require([c["k"] for c in panel["cells"]] == [0, 1, 2], "Cell labels")
    for k, cell in enumerate(panel["cells"]):
        vertices = list(map(point, cell["polygon"]))
        # Equal norms reduce the distance comparison to (m_k - m_j) · x >= 0.
        # A closed budget ball reduces that margin by budget * sqrt(3).
        normals = {j: sub(means[k], m) for j, m in enumerate(means) if j != k}
        cut = Q(F(budget))*ROOT
        planes = [(n, cut) for n in normals.values()]
        planes += [(n, Q(-extent)) for n in
                   ((ONE, ZERO), (ZERO-ONE, ZERO), (ZERO, ONE), (ZERO, ZERO-ONE))]
        # Enumerate feasible intersections independently of the renderer's clipping.
        corners = set()
        for ((a, b), c), ((d, e), f) in combinations(planes, 2):
            det = a*e-b*d
            if det == ZERO:
                continue
            v = ((c*e-b*f)/det, (a*f-c*d)/det)
            if all((dot(n, v)-t).nonnegative() for n, t in planes):
                corners.add(v)
        require(len(vertices) == len(corners) and set(vertices) == corners, f"Cell {k} corners")
        for u, v in zip(vertices, vertices[1:]+vertices[:1]):
            require(any(dot(n, u) == dot(n, v) == t for n, t in planes), f"Cell {k} perimeter")
        edges = []
        for j, normal in normals.items():
            ids = [i for i, v in enumerate(vertices) if dot(normal, v) == cut]
            require(len(ids) == 2, f"Cell {k} bisector against {j}")
            edges.append({"against": j, "indices": ids, "included": k < j})
        require(cell["edges"] == edges, f"Cell {k} tie rule")
        apex = scale(Q(F(2*budget, 3))*ROOT, means[k])
        require(cell["apex"] == vertices.index(apex) and cell["apex_included"] is (k == 0),
                f"Cell {k} apex and triple tie")


def check_clearance(fig1, eps):
    gap = fig1["clearance"]
    a, b = map(point, gap["ends"])
    mid, length = point(gap["midpoint"]), F(gap["length"])
    span = sub(a, b)
    require(gap["labels"] == [0, 1] and sub(a, mid) == sub(mid, b), "Clearance midpoint and cells")
    require(length == 2*eps == 10 and dot(span, span) == Q(length**2), "Clearance length")
    # Check the common perpendicular against the actual, independently verified edges.
    for k, p in enumerate((a, b)):
        cell = fig1["safe"]["cells"][k]
        edge, = (e for e in cell["edges"] if e["against"] == 1-k)
        u, v = (point(cell["polygon"][i]) for i in edge["indices"])
        require(dot(span, sub(v, u)) == ZERO, f"Clearance perpendicular to edge of cell {k}")
        require(dot(span, sub(p, u)) == ZERO and dot(sub(p, u), sub(v, p)).nonnegative(),
                f"Clearance endpoint on edge of cell {k}")


def check_circles(data, means):
    circle = data["unit_circle"]
    n = circle["per_quadrant"]
    require(n == 128 and len(circle["knots"]) == 4*n, "Circle resolution")
    for i, knot in enumerate(circle["knots"]):
        x, y = map(F, knot)
        for _ in range(i//n):
            x, y = y, -x
        require(x*x+y*y == 1 and x > 0 and y/(1+x) == F(i % n, n), f"Circle knot {i}")
    contours = data["fig1"]["contours"]
    require([(c["k"], F(c["radius"])) for c in contours] ==
            [(k, r) for k in range(3) for r in (F(1, 2), 1)], "Density contours")
    for c in contours:
        require(point(c["center"]) == means[c["k"]] and
                F(c["log_peak_over_density"]) == F(c["radius"])**2/2, "Gaussian density level")


def check_attack(data, means, eps, proof):
    w, disk = data["fig2"], data["proof_disk"]
    threshold, = numbers(proof, r"let tail := \{x : Point 2 \| (\d+) ≤ ‖x‖ \^ 2\}")
    r = F(disk["radius"])
    require(point(disk["center"]) == ORIGIN and disk["closed"] is False and
            r > 0 and r*r == threshold and r+1 == eps, "Open proof disk and Markov threshold")
    require("by_cases hk : k = 0" in proof and
            numbers(proof, r"refine ⟨_, vertex_norm (\d+), .*?refine ⟨_, vertex_norm (\d+),") ==
            (1, 0) and w["wrong_vertex"] == [1, 0, 0], "exists_wrong_vertex cases")
    for k, j in enumerate(w["wrong_vertex"]):
        y = means[j]
        distances = [dot(sub(y, m), sub(y, m)) for m in means]
        require(j != k and distances[j] == ZERO and distances.count(ZERO) == 1 and
                dot(y, y) == Q((eps-r)**2), f"Reachable wrong prediction for class {k}")
    x, y, delta = (point(w[key]) for key in ("x", "y", "delta"))
    k, multiplier = w["true_label"], F(w["x_scale"])
    require(k == 1 and multiplier == 3 and x == scale(Q(multiplier), means[k]), "Attack multiplier")
    require(y == means[w["wrong_vertex"][k]]
            and (Q(r*r)-dot(x, x)).nonnegative() and dot(x, x) != Q(r*r), "Attack endpoints")
    delta_sq = F(w["delta_sq"])
    require(delta == sub(y, x) and dot(delta, delta) == Q(delta_sq) and delta_sq == 13 < eps**2,
            "Squared perturbation length and budget")
    reach, t = w["reach_disk"], point(w["tangent"])
    require(reach["closed"] is True and point(reach["center"]) == y and F(reach["radius"]) == eps
            and dot(t, t) == Q(r*r) and dot(sub(t, y), sub(t, y)) == Q(F(eps**2)), "Disk tangency")
    return threshold


def check_risks(w, proof, threshold, label, gap):
    dimension, = numbers(proof, r"∂multivariateGaussian m 1\) = (\d+) \+ ‖m‖ \^ 2")
    num, den = numbers(proof, r"lemma nearest_error_lower_bound \(k : Fin 3\) : (\d+) / (\d+) ≤ "
                       r"\(classLaw \(p := 2\) le_rfl 1 k\).real \(errorEvent 5 \(nearestMean le_rfl 1\) k\)")
    moment = dimension + 1
    tail = F(moment, threshold)
    lower = 1-tail
    require(dimension == 2 and F(w["moment"]) == moment and F(w["tail_threshold"]) == threshold
            and F(w["tail_upper"]) == tail, "Second moment and Markov bound")
    require(lower == F(num, den) and list(map(F, w["nearest_lower_by_class"])) == [lower]*3
            and list(map(F, w["nearest_interval"])) == [lower, 1], "Nearest-mean risk bounds")
    k, num, den = numbers(proof, r"robustRisk hp μ ε \(fun _ => (\d+)\) = (\d+) / (\d+)")
    errors = [int(j != k) for j in range(3)]
    risk = F(sum(errors), 3)
    require(k == label == w["constant_label"] and errors == w["constant_errors"]
            and risk == F(num, den) == F(w["constant_risk"]), "Constant rule risk")
    require(list(map(F, w["gap_interval"])) == [risk, lower] and
            lower-risk == gap == F(w["gap"]) > 0, "explicit_risk_gap")
    require(list(map(F, w["risk_ticks"])) == [F(j, 48) for j in range(49)],
            "Risk scale must show all 49 ticks from 0 to 1 in steps of 1/48")


def metadata(raw, ext):
    if ext == "png":
        with Image.open(BytesIO(raw)) as image:
            image.verify()
            return image.info
    # Read the PDF info dictionary from the same bytes that passed the hash check.
    info = subprocess.check_output(["pdfinfo", "-"], input=raw).decode("utf-8")
    return dict(re.findall(r"^(Title|Subject):[ \t]*(.*)$", info, re.M))


def check_files(manifest, data):
    ids = [entry["id"] for entry in manifest]
    require(ids == ["fig1", "fig2"], "Manifest figure IDs")
    # The embedded digest precedes rendering, so it excludes the resulting file hashes.
    dataset = {key: value for key, value in data.items() if key != "artifacts"}
    payload = json.dumps([dataset, manifest], sort_keys=True, separators=(",", ":")).encode("utf-8")
    subject = "figures_data + manifest " + sha256(payload).hexdigest()
    for entry in manifest:
        require(entry["title"].strip() and entry["caption"].strip(), "Missing title or caption")
        for ext, signature in (("pdf", b"%PDF-"), ("png", b"\x89PNG\r\n\x1a\n")):
            name = f"{entry['id']}.{ext}"
            require(entry[ext] == f"figures/{name}", f"Manifest path for {name}")
            raw = (HERE / name).read_bytes()
            require(len(raw) > 500 and raw.startswith(signature) and
                    sha256(raw).hexdigest() == data["artifacts"][name], f"Invalid or stale {name}")
            info = metadata(raw, ext)
            require(info.get("Title") == entry["title"], f"Wrong figure title in {name}")
            require(info.get("Subject") == subject, f"Dataset or manifest digest mismatch in {name}")
    return ids


def main():
    checks = []
    try:
        data = json.loads((HERE / "figures_data.json").read_text(encoding="utf-8"))
        manifest = json.loads((HERE / "figures_manifest.json").read_text(encoding="utf-8"))
        proof = lean("Proof.lean")
        means, eps, label, gap = check_model(data["model"], proof)
        checks.append("Lean model, unit vertices and triangle distances")
        check_panel(data["fig1"]["voronoi"], means, 0, F(12, 5), 1)
        check_panel(data["fig1"]["safe"], means, eps, F(10), 4)
        check_clearance(data["fig1"], eps)
        checks.append("Voronoi and robust polygons, edges, apices, ties and perpendicular clearance")
        check_circles(data, means)
        checks.append("Unit circle knots and Gaussian density levels")
        threshold = check_attack(data, means, eps, proof)
        checks.append("Wrong vertices, attack multiplier, perturbation length, disk containment and tangency")
        check_risks(data["fig2"], proof, threshold, label, gap)
        checks.append("Markov bound, class risks, explicit risk gap and all 49 risk ticks")
        ids = check_files(manifest, data)
        checks.append("Manifest, PDF and PNG signatures, hashes, titles and embedded dataset digests")
    except Exception as exc:
        print(json.dumps({"ok": False, "checks": checks, "error": f"{type(exc).__name__}: {exc}"}))
        return 1
    print(json.dumps({"ok": True, "checks": checks, "figure_ids": ids}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
