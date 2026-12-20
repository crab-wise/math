"""Rebuild the two figures from the frozen model, specification and certificate.

The intervention search below uses all ternary subspaces after propagation of
constants. It does not need a solver, cached search output or network access.
"""
from __future__ import annotations

import ast
import hashlib
import json
import subprocess
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
import numpy as np

OUT = Path(__file__).resolve().parent
DISCOVERY = OUT.parent
INFO = json.loads((DISCOVERY / "manifest.json").read_text())
WORK = DISCOVERY.parent.parent / "work" / DISCOVERY.name
if not WORK.is_dir():
    WORK = Path(INFO["work_dir"])


def load_data():
    raw = (WORK / INFO["spec_filename"]).read_bytes()
    verification = json.loads((DISCOVERY / "verify_result.json").read_text())
    assert verification["solved"] and not verification["incomplete_count"]
    assert hashlib.sha256(raw).hexdigest() == verification["actual_spec_sha256"]
    spec = json.loads(raw)
    assert spec["id"] == "sj-net-bcell-diff-mendez2016"
    certificate = json.loads((WORK / INFO["candidate_filename"]).read_text())
    model = (WORK / spec["model_bnet_file"]).read_bytes()
    assert hashlib.sha256(model).hexdigest() == spec["model_bnet_sha256"]
    rules = {}
    for line in model.decode().splitlines()[1:]:
        node, expr = line.split(",", 1)
        rules[node.strip()] = parse(expr)
    assert set(rules) == set(spec["internal_vars"])
    return spec, certificate, rules


def parse(expr):
    return ast.parse(expr.strip().replace("!", "~"), mode="eval").body


def evaluate(tree, x):
    """Kleene order -1 (false), 0 (free) and +1 (true), scalar or vector."""
    if isinstance(tree, ast.Name):
        return x[tree.id]
    if isinstance(tree, ast.UnaryOp) and isinstance(tree.op, ast.Invert):
        return -evaluate(tree.operand, x)
    if isinstance(tree, ast.BinOp):
        a, b = evaluate(tree.left, x), evaluate(tree.right, x)
        if isinstance(tree.op, ast.BitAnd):
            return np.minimum(a, b)
        if isinstance(tree.op, ast.BitOr):
            return np.maximum(a, b)
    raise ValueError(ast.dump(tree))


@lru_cache(None)
def boxes(n):
    return np.array(list(product((-1, 1, 0), repeat=n)), dtype=np.int8).T


def minimal_traps(rules, pins):
    """Each closed box has a closed refinement fixing all forced constants.

    Information only increases under refinement in the three-valued rules.
    Thus no minimal trap is lost by first propagating the pins. Explicitly
    check that every remaining closed box contains a singleton fixed point.
    """
    fixed = {n: 2 * value - 1 for n, value in pins.items()}
    while True:
        free = [n for n in rules if n not in fixed]
        x = dict.fromkeys(free, 0) | fixed
        forced = {n: int(evaluate(rules[n], x)) for n in free}
        forced = {n: b for n, b in forced.items() if b}
        if not forced:
            break
        fixed.update(forced)

    grid = boxes(len(free))
    x = fixed | dict(zip(free, grid))
    closed = np.ones(grid.shape[1], dtype=bool)
    for n in free:
        closed &= (x[n] == 0) | (x[n] == evaluate(rules[n], x))
    subspaces = grid[:, closed].T
    points = subspaces[(subspaces != 0).all(axis=1)]
    assert len(points)
    covered = np.zeros(len(subspaces), dtype=bool)
    for point in points:
        covered |= ((subspaces == 0) | (subspaces == point)).all(axis=1)
    assert covered.all(), f"Non-singleton minimal trap under {pins}"
    return [{n: int(b > 0) for n, b in (fixed | dict(zip(free, p))).items()}
            for p in points]


@dataclass
class Case:
    points: list[dict]
    labels: list[tuple[bool, bool]]

    @property
    def p(self):
        return sum(p for p, h in self.labels)

    @property
    def h(self):
        return sum(h for p, h in self.labels)


def key(clamps):
    return frozenset(clamps.items())


def search(spec, certificate, rules):
    tests = [parse(spec[name + "_predicate"]) for name in ("pathogenic", "healthy")]
    targets = {t["node"]: t["allowed_values"] for t in spec["candidate_drug_targets"]}
    cases = {}
    # Choose distinct targets before values so opposite Bcl6 clamps cannot coexist.
    for k in range(spec["max_mis_size"] + 1):
        for nodes in combinations(targets, k):
            for bits in product(*(targets[n] for n in nodes)):
                clamps = dict(zip(nodes, bits))
                points = minimal_traps(rules, spec["fixed_inputs"] | clamps)
                labels = []
                for point in points:
                    state = {n: 2 * b - 1 for n, b in point.items()}
                    labels.append(tuple(bool(evaluate(t, state) == 1) for t in tests))
                cases[key(clamps)] = Case(points, labels)

    base = cases[key({})]
    assert base.points == certificate["fixed_points"]
    assert [{"subspace": {n: str(b) for n, b in p.items()}} for p in base.points
            ] == certificate["minimal_trap_spaces"]
    assert (base.p, base.h) == (1, 0) and spec["require_healthy_preservation"]
    assert Counter(map(len, cases)) == {0: 1, 1: 13, 2: 77, 3: 275}
    assert sum(len(c.points) for c in cases.values()) == 599
    valid = {s for s, c in cases.items() if c.p == 0 and c.h > 0}
    minimal = {s for s in valid if not any(t < s for t in valid)}
    certified = certificate["minimal_intervention_sets"]
    assert all(len(m["clamps"]) == m["size"] for m in certified)
    assert len(minimal) == len(certified) and minimal == {key(m["clamps"]) for m in certified}
    assert Counter(map(len, minimal)) == {2: 3, 3: 18}
    return cases, minimal


def name(node):
    return {"v_NF_kB": "NF-κB", "v_IL_21R": "IL-21R",
            "v_Irf4": "IRF4"}.get(node, node.removeprefix("v_"))


def intervention_data(cases, minimal):
    rows = [{"v_CD40": 0}, {"v_NF_kB": 0}, {"v_AID": 0}]
    columns = [{"v_Pax5": 1}] + [
        {u: 0, r: bit} for u in ("v_BCR", "v_ERK")
        for r, bit in (("v_Blimp1", 0), ("v_Bcl6", 1), ("v_Bach2", 1))
    ]
    grid = [[key(row | col) for col in columns] for row in rows]
    assert {k for row in grid for k in row} == minimal
    return {
        "id": "fig1",
        "pdf": "figures/healthy_counts.pdf",
        "png": "figures/healthy_counts.png",
        "title": "Healthy trap counts for minimal interventions",
        "caption": (f"Each cell combines the row and column clamps for one of the "
                    f"{len(minimal)} minimal successes. All have at least one healthy "
                    "trap and no pathogenic traps."),
        "row_clamps": rows, "column_clamps": columns,
        "healthy_counts": [[cases[k].h for k in row] for row in grid],
        "pathogenic_counts": [[cases[k].p for k in row] for row in grid],
        "success": {"pathogenic_exactly": 0, "healthy_at_least": 1},
    }


def perturbation_data(spec, certificate, cases):
    nodes = ["v_ERK", "v_NF_kB", "v_STAT3", "v_Bcl6", "v_Irf4", "v_Bach2",
             "v_Pax5", "v_Blimp1", "v_XBP1", "v_AID"]
    groups = []

    def add_group(clamps, criterion=None, verdict=None):
        case = cases[key(clamps)]
        groups.append({
            "clamps": clamps, "label": " + ".join(map(name, clamps)) or "Baseline",
            "criterion": criterion, "verdict": verdict,
            "pathogenic_count": case.p, "healthy_count": case.h,
            "rows": [[point[n] for n in nodes] + [int(p), int(h)]
                     for point, (p, h) in zip(case.points, case.labels, strict=True)],
        })

    add_group({})
    base = cases[key({})]
    for bench, verified in zip(spec["clinical_perturbations"], certificate["clinical_audit"],
                               strict=True):
        clamps = bench["target_clamps"]
        assert bench["name"] == verified["name"] and clamps == verified["target_clamps"]
        assert all(v == 0 for v in clamps.values())
        c = cases[key(clamps)]
        assert (c.p, c.h) == (verified["post_pathogenic_mts"], verified["post_healthy_mts"])
        criterion = bench["published_clinical_effect"]
        matches = {"reduces_pathogenic": c.p < base.p,
                   "eliminates_pathogenic": c.p == 0}[criterion]
        verdict = "MATCH" if matches else "CONTRADICTION"
        assert verdict == verified["verdict"]
        add_group(clamps, criterion, verdict)
    return {
        "id": "fig2",
        "pdf": "figures/perturbation_states.pdf",
        "png": "figures/perturbation_states.png",
        "title": "Fixed points at baseline and under four perturbations",
        "caption": ("Each row shows one fixed point. Summing P and H separately "
                    "within a group counts the pathogenic and healthy traps, "
                    "including one with both labels under BCR blockade alone."),
        "columns": [name(n) for n in nodes] + ["P", "H"],
        "groups": groups, "required_pathogenic_count": 0,
    }


INK = "#18354a"
TEAL = "#086b65"
RUST = "#a73719"


def canvas(height, width, bottom):
    fig = plt.figure(figsize=(6.5, height))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set(xlim=(0, width), ylim=(bottom, 0))
    ax.set_axis_off()
    return fig, ax


def label(ax, x, y, text, *, color=INK, bold=False, align="center"):
    ax.text(x, y, text, ha=align, va="center", color=color,
            weight="bold" if bold else "normal")


def cell(ax, x, y, value, color, dark):
    ax.add_patch(Rectangle((x - .48, y - .46), .96, .92, fc=color, ec="none"))
    label(ax, x, y, str(value), color="white" if dark else INK, bold=dark)


def save(fig, data):
    pdf = DISCOVERY / data["pdf"]
    fig.savefig(pdf, metadata={"CreationDate": None})
    plt.close(fig)
    # Rasterize the exact vector artwork included in the paper.
    png = subprocess.check_output(["pdftoppm", "-singlefile", "-r", "240", "-png", pdf])
    (DISCOVERY / data["png"]).write_bytes(png)


def signed(clamp):
    node, bit = clamp
    return name(node) + ("⁺" if bit else "⁻")


def plot_interventions(data):
    fig, ax = canvas(1.28, 8.52, 5.2)
    centers = [1.7] + [2.85 + j for j in range(3)] + [6 + j for j in range(3)]
    for start, stop in [(0, 1), (1, 4), (4, 7)]:
        left, right = centers[start] - .45, centers[stop - 1] + .45
        header = "Pair" if start == 0 else "Triples with " + signed(
            next(iter(data["column_clamps"][start].items())))
        label(ax, (left + right) / 2, .47, header, bold=True)
        ax.hlines(.95, left, right, color=INK, linewidth=.7)
    for x, col in zip(centers, data["column_clamps"], strict=True):
        label(ax, x, 1.5, signed(list(col.items())[-1]))
    colors = {1: "#e7f1f4", 2: "#8bcac4", 3: TEAL}
    for i, row in enumerate(data["row_clamps"]):
        y = i + 2.55
        label(ax, 1.06, y, signed(next(iter(row.items()))), align="right")
        for x, count in zip(centers, data["healthy_counts"][i], strict=True):
            cell(ax, x, y, count, colors[count], count == 3)
    save(fig, data)


def plot_perturbations(data):
    fig, ax = canvas(3.05, 14.8, 12.35)
    centers = [3 + i for i in range(10)] + [13.25, 14.25]
    for title, left, right in [("Selected nodes", 2.52, 12.48), ("Labels", 12.77, 14.73)]:
        label(ax, (left + right) / 2, .5, title, bold=True)
        ax.hlines(1, left, right, color=INK, linewidth=.7)
    label(ax, 2.32, 1.55, "Clamped off", align="right")
    for x, title in zip(centers, data["columns"], strict=True):
        label(ax, x, 1.55, title)
    y = 2.57
    for group in data["groups"]:
        label(ax, 2.32, y + (len(group["rows"]) - 1) / 2, group["label"], align="right")
        for row in group["rows"]:
            for x, title, bit in zip(centers, data["columns"], row, strict=True):
                active = {"P": RUST, "H": TEAL}.get(title, INK)
                cell(ax, x, y, bit, active if bit else "#eaf0f3", bit)
            y += 1
        y += .30
    save(fig, data)


def main():
    mpl.rcParams.update({"font.size": 8.5, "pdf.fonttype": 42})
    spec, certificate, rules = load_data()
    cases, minimal = search(spec, certificate, rules)
    counts = intervention_data(cases, minimal)
    states = perturbation_data(spec, certificate, cases)
    plot_interventions(counts)
    plot_perturbations(states)
    manifest = json.dumps([counts, states], indent=2, ensure_ascii=False)
    (OUT / "figures_manifest.json").write_text(manifest + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
