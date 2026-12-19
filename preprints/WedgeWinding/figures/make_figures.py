"""Reproduce the return in Nine.trace7304 and the wedge in solved_counterexample."""

import json
from pathlib import Path

import matplotlib.pyplot as plt
import networkx as nx


OUT = Path(__file__).resolve().parent
SLATE, BLUE, TEAL, AMBER = "#1e293b", "#2563eb", "#0d9488", "#d97706"


def factor():
    # Nine.edge encodes the adjacency matrix in row-major order.
    bits = 600253447269346598707656
    graph = nx.Graph()
    graph.add_nodes_from(range(9))
    graph.add_edges_from((i, j) for i in range(9) for j in range(i)
                         if (bits >> (9 * i + j)) & 1)
    assert sum(1 << (9 * i + j) for i in graph for j in graph[i]) == bits
    graph.graph["mask"] = str(bits)  # Preserve all 81 bits in JSON readers.
    return graph


def trace(graph, witness=None):
    """Track vertex 1 using the pre-swap increment and the updated direction."""
    start = [0, 1, 2, 3, 4, 7, 5, 6, 8]
    slots = start.copy()
    index, direction = 0, 1
    vertex = 1
    initial = dict(occupant=start, i=index, forward=direction == 1)
    positive = negative = 0
    counts = [0]
    for _ in range(7304):
        other = (index + 1) % len(slots)
        a, b = slots[index], slots[other]
        positive += a == vertex
        negative += b == vertex
        counts.append(positive - negative)
        if graph.has_edge(a, b):
            direction = -direction
        slots[index], slots[other] = b, a
        index = (index + direction) % len(slots)
    assert (slots, index, direction) == (start, 0, 1)
    assert (positive, negative) == (975, 903)
    if witness is not None:
        witness.update(vertex=vertex, initial=initial, positive=positive, negative=negative,
                       final=dict(occupant=slots, i=index, forward=direction == 1),
                       steps=len(counts) - 1, counts=counts)
    return counts


def draw_trace(ax, counts):
    steps = len(counts) - 1
    ax.set_title("Signed motion of vertex 1 in $G$", pad=11)
    ax.set_axisbelow(True)
    ax.grid(axis="y", color="#e2e8f0", linewidth=0.7)
    ax.axhline(0, color="#94a3b8", linewidth=0.8)
    ax.plot(counts, color=BLUE, linewidth=0.85)
    ax.plot(steps, counts[-1], "o", color=AMBER, markersize=5, clip_on=False)
    ax.set(xlim=(0, steps), ylim=(-8, 94), xlabel="Number of swaps",
           xticks=[0, 2000, 4000, 6000, steps], yticks=range(0, 91, 18))
    ax.spines[["top", "right"]].set_visible(False)
    ax.spines[["bottom", "left"]].set_color("#94a3b8")
    ax.tick_params(length=0, pad=5)


def draw_wedge(ax, graph):
    # Reflection puts both copies of vertex 0 at the same point.
    layout = [(0, 0), (1.16, .52), (2.56, -.52), (.50, 1.48), (2.56, .52),
              (1.16, -.52), (1.86, 0), (1.70, -1.48), (1.70, 1.48)]
    wedge = nx.Graph()
    positions = {}
    for side, color in [(-1, BLUE), (1, TEAL)]:
        copy = nx.relabel_nodes(graph, lambda v: side * v)
        wedge.update(copy)
        pos = {side * v: (side * x, y) for v, (x, y) in enumerate(layout)}
        positions.update(pos)
        nx.draw_networkx_edges(copy, pos, ax=ax, edge_color=color, width=0.9)
        nodes = [v for v in copy if v]
        nx.draw_networkx_nodes(copy, pos, ax=ax, nodelist=nodes, node_size=225,
                               node_color="white", edgecolors=color, linewidths=1.15)
        for v in nodes:
            ax.text(*pos[v], str(abs(v)), ha="center", va="center", zorder=3)
    assert (wedge.number_of_nodes(), wedge.number_of_edges()) == (17, 44)
    ax.scatter(0, 0, s=245, color=AMBER, zorder=3)
    ax.text(0, 0, "0", ha="center", va="center", color="white", zorder=4)
    ax.set(xlim=(-2.84, 2.84), ylim=(-1.76, 1.76), aspect="equal")
    ax.set_title(r"Two copies of $G$ glued at vertex $0$", pad=11)
    ax.set_axis_off()
    return dict(positions=positions, edges=list(wedge.edges), xlim=ax.get_xlim(),
                ylim=ax.get_ylim())


def main(out=OUT):
    graph = factor()
    orbit = {}
    counts = trace(graph, orbit)
    plt.rcParams.update({
        "font.family": "DejaVu Serif", "mathtext.fontset": "dejavuserif",
        "font.size": 9.5, "axes.titlesize": 10.5, "text.color": SLATE,
        "axes.labelcolor": SLATE, "xtick.color": SLATE, "ytick.color": SLATE,
        "pdf.fonttype": 42, "path.simplify": False,
    })
    fig, (left, right) = plt.subplots(1, 2, figsize=(7, 2.9), width_ratios=[1, 1.18])
    fig.subplots_adjust(left=.06, right=.99, bottom=.19, top=.88, wspace=.18)
    draw_trace(left, counts)
    wedge = draw_wedge(right, graph)
    for extension in ("pdf", "png"):
        fig.savefig(out / f"fig1.{extension}", dpi=240, bbox_inches="tight", pad_inches=.08)
    plt.close(fig)

    # counts[k] is the plotted ordinate at swap k. Signed node IDs distinguish
    # the two copies in the drawing, with a single shared ID at zero.
    orbit.update(xlim=left.get_xlim(), ylim=left.get_ylim(), xticks=left.get_xticks().tolist(),
                 yticks=left.get_yticks().tolist(), endpoint=left.lines[-1].get_xydata()[0].tolist())
    data = {"fig1": dict(factor=dict(mask=graph.graph["mask"], vertices=list(graph),
                                    edges=list(graph.edges)), trace=orbit, wedge=wedge)}
    (out / "figures_data.json").write_text(json.dumps(data, allow_nan=False) + "\n",
                                            encoding="utf-8")

    manifest = [{
        "id": "fig1",
        "pdf": "figures/fig1.pdf",
        "png": "figures/fig1.png",
        "title": "Winding before and after gluing at vertex zero",
        "caption": (
            "On the nine-vertex graph $G$, the state returns after $7304$ swaps "
            "and vertex $1$ has signed displacement $975-903=72$, or eight turns. "
            "In the wedge of two copies of $G$ at vertex $0$, every vertex has "
            "zero signed displacement on every closed orbit."
        ),
    }]
    (out / "figures_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n",
                                               encoding="utf-8")
    return fig


if __name__ == "__main__":
    main()
