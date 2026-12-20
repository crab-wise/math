"""Render the frozen Sjögren's Boolean network and its exact synthesis results."""
from pathlib import Path
from collections import Counter
import ast
import hashlib
import json
import math

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import font_manager
from matplotlib.patches import PathPatch, Polygon, Rectangle
from matplotlib.path import Path as Curve
import numpy as np

OUT = Path(__file__).resolve().parent
ROOT = OUT.parent


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


info = read(ROOT / "manifest.json")
work = ROOT.parents[1] / "work" / ROOT.name
if not work.is_dir():
    work = Path(info["work_dir"])
spec = read(work / info["spec_filename"])
cert = read(work / info["candidate_filename"])
skeleton = work / spec["network_skeleton_file"]
audit = cert["synthesis_audit"]
assert spec["id"] == "sj-net-phase23-trial-consistency-synthesis"
assert cert["status"] == "solved" and cert["global_consistency"] == "SAT"
assert hashlib.sha256(skeleton.read_bytes()).hexdigest() == (
    spec["network_skeleton_sha256"]) == audit["network_sha256"]
net = read(skeleton)
rules = net["rules"]
ids = [b["id"] for b in net["mechanism_bits"]]
size = 2 ** len(ids)
ALL = (1 << size) - 1
assert len(rules) == spec["n_nodes"] == 54
assert len(ids) == spec["n_mechanism_bits"] == 16
assert size == audit["parameter_space"] == 65536
assert spec["require_healthy_preservation"]


def parse(expr):
    return ast.parse(expr.replace("!", "~"), mode="eval").body


def names(tree):
    return {t.id for t in ast.walk(tree) if isinstance(t, ast.Name)}


def evaluate(tree, env):
    if isinstance(tree, ast.Name):
        return env[tree.id]
    if isinstance(tree, ast.Constant) and tree.value in (0, 1):
        return ALL * tree.value
    if isinstance(tree, ast.UnaryOp) and isinstance(tree.op, ast.Invert):
        return ALL ^ evaluate(tree.operand, env)
    if isinstance(tree, ast.BinOp):
        a, b = evaluate(tree.left, env), evaluate(tree.right, env)
        if isinstance(tree.op, ast.BitAnd):
            return a & b
        if isinstance(tree.op, ast.BitOr):
            return a | b
    raise ValueError(ast.dump(tree))


# Bit j of each integer represents assignment j, with m1 the low bit of j.
bits = {}
for i, key in enumerate(ids):
    run = 1 << i
    bits[key] = (ALL // (1 + (1 << run))) << run
fixed = bits | {k: v * ALL for k, v in net["fixed_inputs"].items()}
trees = {k: parse(v) for k, v in rules.items()}
deps = {k: names(t) for k, t in trees.items()}
for key, tree in trees.items():
    assert deps[key] <= fixed.keys() | rules.keys()
    # Only parameters may be negated. The transition is monotone in state.
    for op in ast.walk(tree):
        if isinstance(op, ast.UnaryOp):
            assert names(op) <= bits.keys()


def fixed_point(clamps, top):
    """Compute all greatest or least fixed points simultaneously."""
    assert clamps.keys() <= rules.keys() and set(clamps.values()) <= {0, 1}
    locked = {k: v * ALL for k, v in clamps.items()}
    state = dict.fromkeys(rules, ALL if top else 0) | locked
    for _ in range(len(rules) + 1):
        env = fixed | state
        nxt = {k: evaluate(t, env) for k, t in trees.items() if k not in locked}
        nxt.update(locked)
        if nxt == state:
            return state
        state = nxt
    raise AssertionError("Fixed point did not converge")


systemic, gland = "Systemic_ESSDAI_Activity", "Glandular_Inflammation"
assert net["healthy_predicate"] == "!" + systemic
assert net["baseline_predicate"] == systemic + " & " + gland


def outcome(case, field):
    # A positive endpoint can occur iff it holds at the greatest fixed
    # point. A healthy fixed point exists iff the least one is healthy.
    hi = fixed_point(case["target_clamps"], True)
    lo = fixed_point(case["target_clamps"], False)
    residual = evaluate(parse(case[field]), hi)
    healthy = evaluate(parse(net["healthy_predicate"]), lo)
    return residual, healthy & ~residual, hi


valid = evaluate(parse(net["baseline_predicate"]), fixed_point({}, True))
trials = []
for case in spec["clinical_trials"]:
    assert case["endpoint_predicate"] == systemic
    assert case["outcome"] in ("positive_primary", "failed_primary")
    active, cleared, _ = outcome(case, "endpoint_predicate")
    match = cleared if case["outcome"] == "positive_primary" else active
    valid &= match
    trials.append(dict(name=case["name"], outcome=case["outcome"],
                       matching_assignments=match.bit_count(), cumulative=valid.bit_count()))
assert trials == audit["trials"] and len(trials) == 10
N = valid.bit_count()
assert N == cert["consistent_model_count"] == 360
assert valid == evaluate(parse(audit["consistency_iff"]),
                         {f"m{i}": v for i, v in enumerate(bits.values(), 1)})

FORCED, OUTSIDE, OPEN = "FORCED_TRUE", "RULED_OUT", "UNDERDETERMINED"
hyp = {}
for key, ref in zip(ids, cert["hypothesis_deductions"], strict=True):
    n = (valid & bits[key]).bit_count()
    status = FORCED if n == N else OUTSIDE if n == 0 else OPEN
    assert (key, n, N-n, status) == tuple(ref[k] for k in
            ("id", "true_count", "false_count", "status"))
    hyp[key] = (status, n)
counts = Counter(s for s, _ in hyp.values())
assert counts == {FORCED: 1, OUTSIDE: 5, OPEN: 10}

UNIV, SOME, NONE = "UNIVERSAL_COLLAPSE", "CONTINGENT", "UNIVERSALLY_INEFFECTIVE"
regimens = []
# The itemized data and verification cover 18 entries despite "14" in the prose.
for case, ref in zip(spec["combination_candidates"], cert["combination_inference"], strict=True):
    assert all(ref[k] == v for k, v in case.items())
    assert case["target_predicate"] == systemic + " | " + gland
    residual, success, hi = outcome(case, "target_predicate")
    n = (valid & success).bit_count()
    status = UNIV if n == N else NONE if n == 0 else SOME
    assert n == ref["success_count"] and status == ref["status"]
    assert (valid & residual).bit_count() == ref["failure_count"] == N-n
    assert (valid & hi[systemic]).bit_count() == ref["systemic_persistence_count"]
    assert (valid & hi[gland]).bit_count() == ref["glandular_persistence_count"]
    regimens.append((case["name"].split(" (")[0], status, n))
regimens.sort(key=lambda row: -row[2])
classes = Counter(s for _, s, _ in regimens)
assert classes == {UNIV: 1, SOME: 13, NONE: 4}

# All layout coordinates are in typographic points, measured from the top left.
font = "Lato" if any(f.name == "Lato" for f in font_manager.fontManager.ttflist) else "DejaVu Sans"
mpl.rcParams.update({"font.family": font, "font.size": 9.5, "pdf.fonttype": 42,
                     "axes.spines.right": False, "axes.spines.top": False,
                     "figure.facecolor": "white", "savefig.facecolor": "white"})
INK, MUTED, RULE = "#162E42", "#475F70", "#CEDAE2"
TEAL, RUST, BLUE = "#007963", "#B94120", "#2866A2"
colors = {FORCED: TEAL, OUTSIDE: RUST, OPEN: BLUE, UNIV: TEAL, SOME: BLUE, NONE: MUTED}
markers = {FORCED: "D", OUTSIDE: "s", OPEN: "o"}


def canvas(w, h):
    fig = plt.figure(figsize=(w/72, h/72), dpi=144)
    ax = fig.add_axes([0, 0, 1, 1], xlim=(0, w), ylim=(h, 0))
    ax.set_axis_off()
    return fig, ax


def label(ax, x, y, s, color=INK, weight="normal", align="left", fs=9.5, **kw):
    return ax.text(x, y, s, color=color, fontsize=fs, weight=weight, ha=align,
                   va="center", clip_on=False, **kw)


def box(ax, x, y, w, h, color):
    ax.add_patch(Rectangle((x, y), w, h, fc=color, ec="none", clip_on=False))


def line(ax, x1, y1, x2, y2):
    ax.plot([x1, x2], [y1, y2], color=RULE, lw=.65)


def save(fig, name):
    for ext in ("pdf", "png"):
        fig.savefig(OUT / f"{name}.{ext}", dpi=240, bbox_inches="tight", pad_inches=.08)
    plt.close(fig)

# Short display labels in the skeleton's rule and mechanism order.
node_labels = """Stress|Apoptosis|Ro/La|Epi BAFF|Epi APRIL|CXCL13|MHC II|Epi CD40|FcRn|Circ. IgG|IgG IC|FcγR|TLR7/9|IRF5/7|IFN-I|IFNAR|TYK2|JAK1|STAT1|ISGs|APC|CD28|TCR|ICOS|Tfh|CD40L|IL-21|IL-21R|IL-6/R|IL-23R|STAT3|IFNGR|Th1|Th17|TNFα|BAFF|APRIL|BAFFR|TACI/BCMA|CD40|CD20|BCR|SYK|BTK|NF-κB c|NF-κB nc|Memory B|GC B|Plasmablast|LLPC|Local IgG|ESSDAI|Gland|Salivary dysfunction""".split("|")
node_text = dict(zip(rules, node_labels, strict=True))
descriptions = dict(zip(ids, [
    "GC B cells persist after CD20 loss",
    "Memory B cells persist after CD20 loss",
    "Autonomous plasma cell niche",
    "APRIL sustains TACI/BCMA alone",
    "Local IgG bypasses FcRn",
    "Epithelial stress sustains IFN-I alone",
    "Tfh activation bypasses CD28",
    "Non-Tfh cells express CD40L",
    "FcγR activates BTK",
    "FcγR signaling requires BTK",
    "GC B cell persistence requires BTK",
    "Plasmablasts bypass CD40",
    "TNFα and Th1 suffice for ESSDAI",
    "IL-6 and Th17 suffice for ESSDAI",
    "IFN-I/STAT1 signaling suffices for ESSDAI",
    "Th1 and Th17 sustain gland inflammation",
], strict=True))


def network(ax, center, radius):
    # The edges denote *syntactic* state dependencies, including conditional
    # terms. No constant input or mechanism bit is counted as a state node.
    edges = [(a, b) for b in rules for a in rules if a in deps[b]]
    assert len(edges) == 150
    attached = {b: [k for k in ids if k in deps[b]] for b in rules}
    assert set().union(*attached.values()) == set(ids)
    angles = dict(zip(rules, np.arange(len(rules)) * (2*math.pi/len(rules)) + math.radians(52)))
    unit = {k: np.array([math.cos(a), math.sin(a)]) for k, a in angles.items()}
    center = np.array(center)
    for src, dst in edges:
        u, v = unit[src], unit[dst]
        # Bend nearby connections inward and fan incoming tips in angular
        # order so parallel inputs remain distinguishable at the target.
        delta = (angles[src] - angles[dst]) % (2*math.pi)
        inputs = sorted(deps[dst] & rules.keys(),
                        key=lambda k: (angles[k]-angles[dst]) % (2*math.pi))
        offset = (len(inputs)-1)/2 - inputs.index(src)
        side = np.array([-v[1], v[0]])
        tip = center + (radius-4)*v + offset*side*min(2.5, 9/len(inputs))
        start = center + (radius-1)*u
        r = radius - 11 - 15 * math.sin(delta/2)
        controls = [center + r*u, center + r*v + (tip-center)@side*side]
        end = tip - 2*v
        path = Curve([start, *controls, end], [Curve.MOVETO] + [Curve.CURVE4]*3)
        ax.add_patch(PathPatch(path, fill=False, lw=.48, ec="#69899D", alpha=.48))
        ax.add_patch(Polygon([tip, end-side*.83, end+side*.83], fc=MUTED, ec="none"))
    for k, theta in angles.items():
        u = unit[k]
        p = center + u*radius
        side = np.array([-u[1], u[0]])
        keys = attached[k]
        if not keys:
            ax.plot(*p, "o", ms=3.3, mec="none", mfc="#698295")
        for i, key in enumerate(keys):
            status = hyp[key][0]
            d = min(6.4, 10.8/len(keys))
            pos = p + side*d*(i-(len(keys)-1)/2)
            ax.plot(*pos, marker=markers[status], ms=d-.5, mec="none", mfc=colors[status])
        left = u[0] < 0
        label(ax, *(p + 5.6*u), node_text[k], weight="bold" if keys else "normal",
              align="right" if left else "left", rotation_mode="anchor",
              rotation=-math.degrees(theta) + (180 if left else 0))
    return len(edges)


def figure_one():
    fig, ax = canvas(512, 284)
    x = 298
    label(ax, 0, 7, "A   Boolean signaling network", weight="bold", fs=12)
    label(ax, x, 7, "B   Mechanistic hypotheses", weight="bold", fs=12)
    n_edges = network(ax, (145, 145), 92)
    label(ax, x, 25, "Markers classify hypotheses in rules", MUTED)
    label(ax, 512, 25, f"True / {N}", MUTED, "bold", "right")
    y = 42
    for status, title in [(FORCED, "Forced true"), (OUTSIDE, "Ruled out"),
                          (OPEN, "Underdetermined")]:
        col = colors[status]
        box(ax, x, y-6.5, 214, 13, mpl.colors.to_rgba(col, .09))
        ax.plot(x+7, y, marker=markers[status], ms=5.6, mfc=col, mec="none")
        label(ax, x+15, y, f"{title} ({counts[status]})", col, "bold", fs=10)
        y += 13.5
        for key, (s, n) in hyp.items():
            if s == status:
                label(ax, x+2, y, descriptions[key])
                label(ax, 510, y, str(n), col, "bold", "right")
                y += 12.05
        y += 3
    save(fig, "fig1")
    return dict(title="Sjögren’s signaling network and mechanistic constraints",
                caption=f"Arrows show {n_edges} dependencies among {len(rules)} nodes, with one colored marker per hypothesis in each rule. All {N} models require BTK for germinal center B cell persistence, rule out {counts[OUTSIDE]} hypotheses and leave {counts[OPEN]} unresolved.")


def figure_two():
    fig, ax = canvas(512, 268)
    x = 240
    label(ax, 0, 7, "A   Trial consistency", weight="bold", fs=12)
    label(ax, x, 7, "B   Models with both endpoints suppressed", weight="bold", fs=12)
    label(ax, 0, 25, f"Models matching each of {len(trials)} trial outcomes", MUTED, fs=10)
    for xx, s, title in [(x, UNIV, "Universal"), (x+86, SOME, "Contingent"),
                         (x+178, NONE, "No collapse")]:
        ax.plot(xx+3, 25, "o", ms=6, mfc="white" if s == NONE else colors[s],
                mec=colors[s], mew=1.2)
        label(ax, xx+11, 25, f"{title} ({classes[s]})", colors[s], "bold")
    line(ax, 0, 36, 222, 36)
    line(ax, x, 36, 512, 36)
    label(ax, 0, 47, "Intervention", weight="bold")
    label(ax, 145, 47, "Alone", weight="bold", align="center")
    label(ax, 197, 47, "All so far", weight="bold", align="center")
    y = 64
    prev = None
    for row in trials:
        if row["outcome"] != prev:
            prev = row["outcome"]
            label(ax, 0, y, "Positive primary endpoint" if prev == "positive_primary"
                  else "Failed primary endpoint", MUTED, "bold")
            y += 15.8
        drug = row["name"].split(" (")[0].replace(" / ", "/")
        label(ax, 0, y, drug)
        for mid, field in [(145, "matching_assignments"), (197, "cumulative")]:
            n = row[field]
            tint = .07 + .36 * math.sqrt(n/size)
            box(ax, mid-25, y-7.3, 50, 14.6, mpl.colors.to_rgba(BLUE, tint))
            label(ax, mid, y, f"{n:,}", INK, "bold" if field=="cumulative" else "normal", "center")
        y += 15.8
    line(ax, 0, 247, 222, 247)
    label(ax, 0, 259, f"{N:,} of {size:,} models match all trials", TEAL, "bold", fs=10)
    start, end = 377, 484
    y = 46
    for i, (name, status, n) in enumerate(regimens):
        if i and regimens[i-1][1] != status:
            line(ax, x, y-6, 512, y-6)
            y += 2
        label(ax, x, y, name)
        box(ax, start, y-3.2, end-start, 6.4, "#E7EDF2")
        if n:
            box(ax, start, y-3.2, (end-start)*n/N, 6.4, colors[status])
        else:
            ax.plot(start, y, "o", mfc="white", mec=colors[status], mew=1.2, ms=5)
        label(ax, 512, y, str(n), colors[status], "bold", "right")
        y += 12.35
    save(fig, "fig2")
    winner = regimens[0][0].replace(" + ", " plus ").replace("Brepocitinib", "brepocitinib")
    return dict(title="Trial consistency and joint endpoint suppression",
                caption=f"Single and cumulative trial counts show how {len(trials)} outcomes narrow {size:,} models to {N}. Of {len(regimens)} simulated regimens, only {winner.lower()} suppresses systemic ESSDAI activity and glandular inflammation in every consistent model.")


if __name__ == "__main__":
    rows = []
    for i, draw in enumerate([figure_one, figure_two], 1):
        stem = f"fig{i}"
        rows.append(dict(id=stem, pdf=f"figures/{stem}.pdf", png=f"figures/{stem}.png", **draw()))
    (OUT / "figures_manifest.json").write_text(
        json.dumps(rows, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
