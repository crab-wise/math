#!/usr/bin/env python3
"""Verify the frozen SjogrensClinicalSynthesisZ3 plots, without writing to the paper.

The oracle below uses Boolean arrays and in-place monotone sweeps. No solver or
plotter data/functions are imported. The reviewed renderer runs only as the
subject of a test: inspect its Matplotlib artists and compare the resulting
files with the published artifacts, ignoring only PDF creation times.
"""
import ast
from collections import Counter
from hashlib import sha256
import json
import math
from pathlib import Path
import re
import runpy
from tempfile import TemporaryDirectory
from unittest.mock import patch

import matplotlib as mpl
mpl.use("Agg")
from matplotlib.figure import Figure
from matplotlib.patches import PathPatch, Polygon, Rectangle
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
WORK = ROOT.parents[1] / "work" / "SjogrensClinicalSynthesisZ3"
SYS, GLAND = "Systemic_ESSDAI_Activity", "Glandular_Inflammation"
FORCED, OUT, OPEN = "FORCED_TRUE", "RULED_OUT", "UNDERDETERMINED"
ALL, SOME, NONE = "UNIVERSAL_COLLAPSE", "CONTINGENT", "UNIVERSALLY_INEFFECTIVE"

# Reviewed abbreviations, keyed by full identifiers rather than display order.
NODES = dict(line.split(" ", 1) for line in """SGEC_Stress Stress
SGEC_Apoptosis Apoptosis
Ro_La_AutoAg Ro/La
Epithelial_BAFF Epi BAFF
Epithelial_APRIL Epi APRIL
Epithelial_CXCL13 CXCL13
Epithelial_MHC_II MHC II
Epithelial_CD40 Epi CD40
FcRn_Recycling FcRn
Circulating_AutoAb_IgG Circ. IgG
Immune_Complex IgG IC
FcgR_Myeloid FcγR
TLR7_9_pDC TLR7/9
IRF5_IRF7 IRF5/7
TypeI_IFN IFN-I
IFNAR IFNAR
TYK2 TYK2
JAK1 JAK1
STAT1 STAT1
ISG_Module ISGs
APC_Activation APC
CD28_Tcell CD28
TCR_Signal TCR
ICOS_Axis ICOS
Tfh_Activation Tfh
CD40L CD40L
IL21 IL-21
IL21R IL-21R
IL6_IL6R IL-6/R
IL23R IL-23R
STAT3 STAT3
IFNGR IFNGR
Th1_IFNG Th1
Th17_IL17 Th17
TNFa TNFα
BAFF_Ligand BAFF
APRIL_Ligand APRIL
BAFFR BAFFR
TACI_BCMA TACI/BCMA
CD40 CD40
CD20_Mature_B CD20
BCR BCR
SYK SYK
BTK BTK
NFkB_Canonical NF-κB c
NFkB_NonCanonical NF-κB nc
Memory_B Memory B
Ectopic_GC_B GC B
Plasmablast Plasmablast
LongLived_PlasmaCell LLPC
Local_IgG_AutoAb Local IgG
Systemic_ESSDAI_Activity ESSDAI
Glandular_Inflammation Gland
Salivary_Dysfunction Salivary dysfunction""".splitlines())

HYP = {
    "m_gc_survives_cd20_depletion": "GC B cells persist after CD20 loss",
    "m_memory_b_persists_no_cd20": "Memory B cells persist after CD20 loss",
    "m_llpc_niche_autonomous": "Autonomous plasma cell niche",
    "m_april_drives_taci": "APRIL sustains TACI/BCMA alone",
    "m_local_ic_bypasses_fcrn": "Local IgG bypasses FcRn",
    "m_epi_ifn_autoloop": "Epithelial stress sustains IFN-I alone",
    "m_tfh_bypasses_cd28": "Tfh activation bypasses CD28",
    "m_non_tfh_cd40l": "Non-Tfh cells express CD40L",
    "m_btk_in_fcgr_cascade": "FcγR activates BTK",
    "m_btk_blocks_fcgr": "FcγR signaling requires BTK",
    "m_gc_requires_btk": "GC B cell persistence requires BTK",
    "m_extrafollicular_pb_bypasses_cd40": "Plasmablasts bypass CD40",
    "m_tnf_sufficient_essdai": "TNFα and Th1 suffice for ESSDAI",
    "m_il6_sufficient_essdai": "IL-6 and Th17 suffice for ESSDAI",
    "m_ifn_alone_essdai": "IFN-I/STAT1 signaling suffices for ESSDAI",
    "m_tcell_alone_glandular": "Th1 and Th17 sustain gland inflammation",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def frozen(path, digest):
    data = path.read_bytes()
    require(sha256(data).hexdigest() == digest, f"changed frozen file {path}")
    return data


def expression(source, parameters):
    """Build Boolean array operations, rejecting negative state dependencies."""
    def build(t):
        if isinstance(t, ast.Name):
            return lambda env: env[t.id]
        if isinstance(t, ast.Constant) and t.value in (0, 1):
            return lambda env: env[str(t.value)]
        if isinstance(t, ast.UnaryOp) and isinstance(t.op, ast.Invert):
            for symbol in ast.walk(t.operand):
                if isinstance(symbol, ast.Name):
                    require(symbol.id in parameters, f"negative state in {source}")
            arg = build(t.operand)
            return lambda env: np.logical_not(arg(env))
        if isinstance(t, ast.BinOp):
            op = {ast.BitAnd: np.logical_and, ast.BitOr: np.logical_or}[type(t.op)]
            left, right = build(t.left), build(t.right)
            return lambda env: op(left(env), right(env))
        raise ValueError(f"unsupported expression {source}")
    return build(ast.parse(source.replace("!", "~"), mode="eval").body)


def verify_models(spec, net, cert, checks):
    audit = cert["synthesis_audit"]
    bits = [b["id"] for b in net["mechanism_bits"]]
    rules = net["rules"]
    size = 2 ** len(bits)
    require(cert["status"] == "solved" and cert["global_consistency"] == "SAT"
            and audit["network_sha256"] == spec["network_skeleton_sha256"]
            and size == audit["parameter_space"], "certificate identity")
    require(set(rules) == NODES.keys() and len(rules) == spec["n_nodes"]
            and bits == list(HYP) and len(bits) == spec["n_mechanism_bits"],
            "incomplete node or mechanism map")
    require(spec["require_healthy_preservation"] and net["healthy_predicate"] == "!" + SYS
            and net["baseline_predicate"] == f"{SYS} & {GLAND}", "endpoint definitions")
    index = np.arange(size)
    params = {key: (index & (1 << i)) != 0 for i, key in enumerate(bits)}
    numbered = {f"m{i}": params[key] for i, key in enumerate(bits, 1)}
    constants = {str(i): np.full(size, i, dtype=bool) for i in (0, 1)}
    fixed = {k: constants[str(v)] for k, v in net["fixed_inputs"].items()}
    updates = {k: expression(v, params) for k, v in rules.items()}

    def formula(source):
        return expression(source, numbered)(numbered | constants)

    def limit(clamps, initial):
        # Every coordinate update is monotone. Starting at either extreme,
        # a nonstationary sweep flips at least one of the free bits per
        # unfinished assignment. The limit bounds every other fixed point.
        require(clamps.keys() <= rules.keys(), "unknown clamp")
        env = constants | fixed | params | dict.fromkeys(rules, constants[str(initial)])
        env.update({k: constants[str(v)] for k, v in clamps.items()})
        free = [k for k in rules if k not in clamps]
        for _ in range(len(free) + 1):
            changed = False
            for k in free:
                value = updates[k](env)
                if not np.array_equal(value, env[k]):
                    changed = True
                    env[k] = value
            if not changed:
                return env
        raise ValueError(f"fixed point did not converge for {clamps}")

    base = limit({}, 1)
    valid = base[SYS] & base[GLAND]
    for case, row in zip(spec["clinical_trials"], audit["trials"], strict=True):
        require(case["endpoint_predicate"] == SYS, case["name"])
        clamps = case["target_clamps"]
        active = limit(clamps, 1)[SYS]
        matches = {"failed_primary": active,
                   "positive_primary": ~active & ~limit(clamps, 0)[SYS]}[case["outcome"]]
        valid &= matches
        require(row == dict(name=case["name"], outcome=case["outcome"],
                            matching_assignments=int(matches.sum()), cumulative=int(valid.sum())),
                f"trial mismatch {case['name']}")
    n = int(valid.sum())
    require(n > 0 and n == cert["consistent_model_count"]
            and np.array_equal(valid, formula(audit["consistency_iff"])), "consistency set")
    checks.append(f"{size} assignments, baseline and {len(audit['trials'])} trial truth tables, {n} survivors")

    def witness(values, mask):
        require(values.keys() == params.keys() and set(values.values()) <= {0, 1},
                "malformed witness")
        j = sum(values[k] << i for i, k in enumerate(bits))
        require(valid[j] and mask[j], f"invalid witness {values}")

    witness(cert["witness_mechanism"], valid)
    for bit, row in zip(net["mechanism_bits"], cert["hypothesis_deductions"], strict=True):
        key = bit["id"]
        yes = params[key]
        count = int((valid & yes).sum())
        status = FORCED if count == n else OUT if not count else OPEN
        require((key, bit["description"], count, n-count, status) ==
                tuple(row[f] for f in ("id", "hypothesis", "true_count", "false_count", "status")),
                f"hypothesis mismatch {key}")
        if status == OPEN:
            witness(row["witness_true"], yes)
            witness(row["witness_false"], ~yes)
    checks.append(f"{len(bits)} mechanism deductions and consistent witness pairs")

    for case, row in zip(spec["combination_candidates"], cert["combination_inference"], strict=True):
        require(case.items() <= row.items() and case["target_predicate"] == f"{SYS} | {GLAND}",
                f"candidate definition {case['name']}")
        hi, lo = (limit(case["target_clamps"], start) for start in (1, 0))
        failed = valid & (hi[SYS] | hi[GLAND])
        success = valid & ~failed & ~lo[SYS]
        count = int(success.sum())
        status = ALL if count == n else NONE if not count else SOME
        require(np.array_equal(failed, valid & formula(row["residual_activity_iff"]))
                and count == row["success_count"] and n-count == failed.sum() == row["failure_count"]
                and (valid & hi[SYS]).sum() == row["systemic_persistence_count"]
                and (valid & hi[GLAND]).sum() == row["glandular_persistence_count"]
                and status == row["status"], f"regimen mismatch {case['name']}")
        if status == SOME:
            witness(row["success_witness"], success)
            witness(row["failure_witness"], failed)
    checks.append(f"{len(spec['combination_candidates'])} regimen truth tables, counts and witnesses")


# Plot geometry is in points. Only coordinate roundoff is tolerated. Counts,
# labels, marker types, colors and the rendered bytes are compared exactly.
INK, MUTED, BLUE, GREEN = "#162E42", "#475F70", "#2866A2", "#007963"
COLOR = {FORCED: GREEN, OUT: "#B94120", OPEN: BLUE, ALL: GREEN, SOME: BLUE, NONE: MUTED}
SHAPE = {FORCED: "D", OUT: "s", OPEN: "o"}
rgba = mpl.colors.to_rgba


def near(actual, expected, context):
    require(np.shape(actual) == np.shape(expected)
            and np.allclose(actual, expected, rtol=0, atol=1e-10),
            f"{context} geometry {actual} != {expected}")


class Plot:
    """Consume each artist exactly once, including legends and zero marks."""

    def __init__(self, fig, height):
        self.ax, = fig.axes
        ax = self.ax
        require(ax.get_xlim() == (0, 512) and ax.get_ylim() == (height, 0)
                and not ax.axison and not (fig.texts or fig.images or fig.artists
                or ax.images or ax.collections or ax.artists or ax.tables), "unexpected canvas")
        self.texts, self.lines, self.patches = map(iter, (ax.texts, ax.lines, ax.patches))

    def done(self):
        for artists in (self.texts, self.lines, self.patches):
            extra = next(artists, None)
            require(extra is None, f"unverified artist {extra}")

    def text(self, x, y, value, color=INK, align="left", angle=0):
        t = next(self.texts)
        require(t.get_visible() and t.get_text() == str(value) and t.get_ha() == align
                and rgba(t.get_color()) == rgba(color), f"expected {value!r}, found {t}")
        near(t.get_position(), (x, y), value)
        near(t.get_rotation(), angle % 360, value)

    def box(self, x, y, width, height, color):
        b = next(self.patches)
        require(isinstance(b, Rectangle) and b.get_visible() and b.get_facecolor() == rgba(color),
                f"wrong rectangle or fill at {x}, {y}")
        near(b.get_bbox().bounds, (x, y, width, height), "rectangle")

    def dot(self, xy, shape, size, face, edge="none"):
        line = next(self.lines)
        require(line.get_visible() and line.get_marker() == shape
                and line.get_markersize() == size and rgba(line.get_markerfacecolor()) == rgba(face)
                and rgba(line.get_markeredgecolor()) == rgba(edge), f"wrong marker at {xy}")
        near(line.get_xydata(), [xy], "marker")

    def divider(self, x1, x2, y):
        line = next(self.lines)
        require(line.get_marker() == "None" and line.get_color() == "#CEDAE2", "separator")
        near(line.get_xydata(), [(x1, y), (x2, y)], "separator")


def check_network(plot, rules, hypotheses):
    # Extract distinct syntactic influences before any constant folding.
    names = list(rules)
    deps = {k: set(re.findall(r"[A-Za-z_]\w*", v)) for k, v in rules.items()}
    angles = np.deg2rad(52 + np.arange(len(names)) * 360 / len(names))
    directions = np.column_stack((np.cos(angles), np.sin(angles)))
    origin = np.array([145, 145])
    edges = 0
    for j, dest in enumerate(names):
        incoming = [i for i, k in enumerate(names) if k in deps[dest]]
        order = sorted(incoming, key=lambda i: (i-j) % len(names))
        v = directions[j]
        tangent = np.array([-v[1], v[0]])
        for i in incoming:
            edges += 1
            context = f"{names[i]} -> {dest}"
            curve, head = next(plot.patches), next(plot.patches)
            require(isinstance(curve, PathPatch) and isinstance(head, Polygon)
                    and curve.get_visible() and head.get_visible()
                    and list(curve.get_path().codes) == [1, 4, 4, 4]
                    and head.get_facecolor() == rgba(MUTED), context)
            # Check the directed shaft, both controls and the arrowhead.
            u = directions[i]
            bend = 81 - 7.5 * np.linalg.norm(u-v)
            shift = ((len(order)-1)/2 - order.index(i)) * min(2.5, 9/len(order)) * tangent
            end = origin + 86*v + shift
            near(curve.get_path().vertices,
                 [origin + 91*u, origin + bend*u, origin + bend*v + shift, end], context)
            tip = end + 2*v
            near(head.get_xy(), [tip, end - .83*tangent, end + .83*tangent, tip], context)

    markers = 0
    for key, u, angle in zip(names, directions, angles, strict=True):
        center = origin + 92*u
        attached = [h["status"] for h in hypotheses if h["id"] in deps[key]]
        if not attached:
            plot.dot(center, "o", 3.3, "#698295")
        for i, status in enumerate(attached):
            markers += 1
            spacing = min(6.4, 10.8/len(attached))
            delta = (i - (len(attached)-1)/2) * spacing
            plot.dot(center + delta*np.array([-u[1], u[0]]), SHAPE[status],
                     spacing-.5, COLOR[status])
        left = u[0] < 0
        plot.text(*(origin + 97.6*u), NODES[key], align="right" if left else "left",
                  angle=(180 if left else 0)-math.degrees(angle))
    return edges, markers


def check_one(fig, net, cert):
    p = Plot(fig, 284)
    rows = cert["hypothesis_deductions"]
    n = cert["consistent_model_count"]
    p.text(0, 7, "A   Boolean signaling network")
    p.text(298, 7, "B   Mechanistic hypotheses")
    edges, markers = check_network(p, net["rules"], rows)
    p.text(298, 25, "Markers classify hypotheses in rules", MUTED)
    p.text(512, 25, f"True / {n}", MUTED, "right")
    y = 42
    for status, title in [(FORCED, "Forced true"), (OUT, "Ruled out"), (OPEN, "Underdetermined")]:
        group = [r for r in rows if r["status"] == status]
        color = COLOR[status]
        p.box(298, y-6.5, 214, 13, rgba(color, .09))
        p.dot((305, y), SHAPE[status], 5.6, color)
        p.text(313, y, f"{title} ({len(group)})", color)
        y += 13.5
        for row in group:
            p.text(300, y, HYP[row["id"]])
            p.text(510, y, row["true_count"], color, "right")
            y += 12.05
        y += 3
    p.done()
    return f"fig1: {len(net['rules'])} nodes, {edges} arrows, {markers} mechanism markers, labels and counts"


def check_two(fig, cert):
    p = Plot(fig, 268)
    trials = cert["synthesis_audit"]["trials"]
    size = cert["synthesis_audit"]["parameter_space"]
    n = cert["consistent_model_count"]
    rows = sorted(cert["combination_inference"], key=lambda r: -r["success_count"])
    counts = Counter(r["status"] for r in rows)
    p.text(0, 7, "A   Trial consistency")
    p.text(240, 7, "B   Models with both endpoints suppressed")
    p.text(0, 25, f"Models matching each of {len(trials)} trial outcomes", MUTED)
    for x, status, label in [(243, ALL, "Universal"), (329, SOME, "Contingent"), (421, NONE, "No collapse")]:
        color = COLOR[status]
        p.dot((x, 25), "o", 6, "white" if status == NONE else color, color)
        p.text(x+8, 25, f"{label} ({counts[status]})", color)
    p.divider(0, 222, 36)
    p.divider(240, 512, 36)
    p.text(0, 47, "Intervention")
    p.text(145, 47, "Alone", align="center")
    p.text(197, 47, "All so far", align="center")
    y = 64
    previous = None
    for row in trials:
        if row["outcome"] != previous:
            previous = row["outcome"]
            p.text(0, y, {"positive_primary": "Positive primary endpoint",
                          "failed_primary": "Failed primary endpoint"}[previous], MUTED)
            y += 15.8
        p.text(0, y, row["name"].partition(" (")[0].replace(" / ", "/"))
        for x, count in [(145, row["matching_assignments"]), (197, row["cumulative"])]:
            p.box(x-25, y-7.3, 50, 14.6, rgba(BLUE, .07 + .36*math.sqrt(count/size)))
            p.text(x, y, f"{count:,}", align="center")
        y += 15.8
    p.divider(0, 222, 247)
    p.text(0, 259, f"{n:,} of {size:,} models match all trials", GREEN)
    y = 46
    for i, row in enumerate(rows):
        status, count = row["status"], row["success_count"]
        if i and rows[i-1]["status"] != status:
            p.divider(240, 512, y-6)
            y += 2
        p.text(240, y, row["name"].partition(" (")[0])
        p.box(377, y-3.2, 107, 6.4, "#E7EDF2")
        if count:
            p.box(377, y-3.2, 107*count/n, 6.4, COLOR[status])
        else:
            p.dot((377, y), "o", 5, "white", COLOR[status])
        p.text(512, y, count, COLOR[status], "right")
        y += 12.35
    p.done()
    return f"fig2: {2*len(trials)} trial cells and shades, {len(rows)} regimen bars or zero marks, labels and legends"


def artwork(path):
    data = path.read_bytes()
    if path.suffix == ".pdf":
        data = re.sub(rb"/CreationDate \(D:[^)]*\)", b"/CreationDate ()", data)
    return data


def verify_figures(net, cert, checks):
    renderer = runpy.run_path(str(HERE / "make_figures.py"))
    manifest = json.loads((HERE / "figures_manifest.json").read_bytes())
    require(len(manifest) == 2, "expected two manifest entries")
    savefig = Figure.savefig
    with TemporaryDirectory() as tmp:
        renders = {}

        def capture(fig, path, **kwargs):
            require(path.parent == HERE and path.name not in renders, f"unexpected output {path}")
            renders[path.name] = fig
            return savefig(fig, Path(tmp) / path.name, **kwargs)

        with patch.object(Figure, "savefig", capture):
            for i, draw in enumerate(("figure_one", "figure_two"), 1):
                stem = f"fig{i}"
                metadata = renderer[draw]()
                require(manifest[i-1] == dict(id=stem, pdf=f"figures/{stem}.pdf",
                        png=f"figures/{stem}.png", **metadata), f"{stem} manifest mismatch")
                fig = renders.pop(f"{stem}.pdf")
                require(renders.pop(f"{stem}.png") is fig, f"{stem} has different source figures")
                checks.append(check_one(fig, net, cert) if i == 1 else check_two(fig, cert))
                for ext in ("pdf", "png"):
                    name = f"{stem}.{ext}"
                    require(artwork(HERE / name) == artwork(Path(tmp) / name),
                            f"{name} differs from the verified render")
        require(not renders, f"unexpected renders {list(renders)}")
    checks.append("Both manifest entries and all four published PDF and PNG files match the verified renders")


def main():
    spec = json.loads(frozen(WORK / "ProblemSpec.json",
        "4753c28ac0bc6b0abcdc3db904eb1c65006e2b46099aa2da2d2258cab02c2f1e"))
    net = json.loads(frozen(WORK / spec["network_skeleton_file"], spec["network_skeleton_sha256"]))
    cert = json.loads((WORK / "attempt/certificate.json").read_bytes())
    checks = []
    verify_models(spec, net, cert, checks)
    verify_figures(net, cert, checks)
    print(json.dumps({"ok": True, "checks": checks}))


if __name__ == "__main__":
    main()
