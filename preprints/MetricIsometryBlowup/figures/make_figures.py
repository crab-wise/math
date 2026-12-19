"""Illustrate the weighted product in Lemmas/Product.lean for every R > 1."""

import json
from itertools import combinations, permutations, product
from math import sqrt
from pathlib import Path

import matplotlib.pyplot as plt
import networkx as nx


OUT = Path(__file__).resolve().parent
INK = "#1e293b"
BLUE = "#2563eb"
TEAL = "#0d847b"
# Distances are exact coefficient pairs in the weights 1 and R - 1.
ZERO, UNIT, STEP, LONG = (0, 0), (1, 0), (0, 1), (1, 1)
LABELS = {UNIT: "$1$", STEP: "$R-1$", LONG: "$R$"}
EMBED = {"a": (0, 0), "b": (1, 0), "c": (2, 1)}
CAPTION = (
    "A six-point extension for $R>1$. Blue edges weigh $1$ and teal edges "
    "weigh $R-1$. Drawn lengths carry no metric information. Shortest paths give "
    "$d(a,b)=1$ and $d(a,c)=d(b,c)=R$. Every partial isometry of the filled "
    "vertices extends by permuting both triangles identically and possibly swapping them."
)


def distance(u, v):
    return int(u[0] != v[0]), int(u[1] != v[1])


def example():
    metric = nx.complete_graph(list(EMBED))
    for x, y in metric.edges:
        metric[x][y]["weight"] = UNIT if {x, y} == {"a", "b"} else LONG

    prism = nx.cartesian_product(nx.complete_graph(3), nx.complete_graph(2))
    for u, v in prism.edges:
        prism[u][v]["weight"] = distance(u, v)

    # The three distances 0, 1, R are distinct for every R > 1.
    d = {(x, y): ZERO if x == y else metric[x][y]["weight"]
         for x, y in product(metric, repeat=2)}
    assert all(d[x, y] == distance(EMBED[x], EMBED[y]) for x, y in d)

    # Check the extension property for every injective map on every subset.
    # Independent coordinate permutations preserve both weights separately.
    actions = [{u: (p[u[0]], q[u[1]]) for u in prism}
               for p in permutations(range(3)) for q in permutations(range(2))]
    for g in actions:
        assert set(g.values()) == set(prism)
        assert all(distance(g[u], g[v]) == distance(u, v)
                   for u, v in product(prism, repeat=2))
    for size in range(len(metric) + 1):
        for domain in combinations(metric, size):
            for targets in permutations(metric, size):
                f = dict(zip(domain, targets))
                if all(d[x, y] == d[f[x], f[y]] for x, y in product(domain, repeat=2)):
                    assert any(all(g[EMBED[x]] == EMBED[f[x]] for x in domain)
                               for g in actions)
    return metric, prism


def draw(ax, graph, pos, names, title):
    ax.set_aspect("equal")
    ax.set_axis_off()
    # Each panel uses physical points, so that PDF and PNG share one layout.
    ax.set(xlim=(-120, 120), ylim=(0, 204))
    ax.text(0, 193, title, fontsize=10.5, color=INK, ha="center", va="center")
    # Match the drawing order to the rows serialized below.
    for u, v, weight in sorted(graph.edges(data="weight")):
        x, y = pos[u]
        a, b = pos[v]
        color = {UNIT: BLUE, STEP: TEAL, LONG: INK}[weight]
        ax.plot([x, a], [y, b], color=color, lw=1.6)
        # Label each triangle at its base and the matching at the top spoke.
        if weight == UNIT and y != b:
            continue
        if weight == STEP and x != 0:
            continue
        label_y = min(y, b) + abs(y - b) / 3 if weight == STEP else (y + b) / 2
        ax.text((x + a) / 2, label_y, LABELS[weight], color=color,
                ha="center", va="center", bbox=dict(fc="white", ec="none", pad=1.5))
    for u in sorted(graph):
        x, y = pos[u]
        filled = u in names
        ax.scatter(x, y, s=64, facecolor=INK if filled else "white",
                   edgecolor=INK, linewidth=1.4, zorder=4)
        if filled:
            ax.annotate(f"${names[u]}$", (x, y), xytext=(0, -13), color=INK,
                        textcoords="offset points", ha="center", va="center")


def main():
    metric, prism = example()
    plt.rcdefaults()
    plt.rcParams.update({"font.family": "DejaVu Serif", "font.size": 10,
                         "mathtext.fontset": "dejavuserif", "pdf.fonttype": 42})
    fig, axes = plt.subplots(1, 2, figsize=(480 / 72, 204 / 72))
    fig.subplots_adjust(left=0, right=1, wspace=0, bottom=0, top=1)
    # Concentric equilateral triangles make all nine weighted edges visible.
    triangle = {"a": (-60, 34), "b": (60, 34), "c": (0, 175)}
    corners = [(-sqrt(3), -1), (sqrt(3), -1), (0, 2)]
    pos = {(i, j): (radius * x, 81 + radius * y)
           for i, (x, y) in enumerate(corners) for j, radius in enumerate((47, 20))}
    draw(axes[0], metric, triangle, {x: x for x in metric}, "Three-point metric, $R>1$")
    draw(axes[1], prism, pos, {u: x for x, u in EMBED.items()}, "Six-point extension")
    # No wall-clock timestamp in the PDF. Both formats are reproducible.
    fig.savefig(OUT / "fig1.pdf", dpi=288, metadata={"CreationDate": None})
    fig.savefig(OUT / "fig1.png", dpi=288)
    plt.close(fig)

    data = {
        "figure_id": "fig1",
        "points": list(EMBED.keys()),
        "embed": {k: list(v) for k, v in EMBED.items()},
        "metric_edges": [
            {"u": u, "v": v, "coeff_1": w[0], "coeff_R_minus_1": w[1]}
            for u, v, w in sorted(metric.edges(data="weight"))
        ],
        "prism_vertices": [list(u) for u in sorted(prism.nodes())],
        "prism_edges": [
            {"u": list(u), "v": list(v), "coeff_1": w[0], "coeff_R_minus_1": w[1]}
            for u, v, w in sorted(prism.edges(data="weight"))
        ],
        "weights_formula": "1 * delta + (R - 1) * rho for all R > 1",
    }
    (OUT / "figures_data.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

    manifest = [{
        "id": "fig1",
        "pdf": "figures/fig1.pdf",
        "png": "figures/fig1.png",
        "title": "A six-point extension for every aspect ratio above one",
        "caption": CAPTION,
    }]
    (OUT / "figures_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n",
                                               encoding="utf-8")


if __name__ == "__main__":
    main()
