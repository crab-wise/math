#!/usr/bin/env python3
"""Check fig1 against the frozen dynamics and Nine's concrete Lean witnesses.

Lean supplies the reduction from all closed wedge orbits to localTest. We
check that finite hypothesis directly, using integer arrays of decoded table
entries rather than the proof's bit-parallel addition and exchange circuits.
"""
import json
from itertools import permutations
from math import factorial
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import matplotlib
from matplotlib.collections import LineCollection, PathCollection
import numpy as np

matplotlib.use("Agg")
import make_figures

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def numbers(source, pattern):
    match = re.search(pattern, source)
    require(match, f"Missing Lean formula: {pattern}")
    return tuple(map(int, match.groups()))


def compact(text):
    return " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S).split())


def check_statement():
    s = compact((ROOT / "Statement.lean").read_text(encoding="utf-8"))
    # Accept only the formulas implemented by the replay below.
    for formula in (
        "occupant : ZMod (Fintype.card V) ≃ V i : ZMod (Fintype.card V) forward : Bool",
        "let forward := if G.Adj (s.occupant s.i) (s.occupant (s.i + 1)) "
        "then !s.forward else s.forward { occupant := (Equiv.swap s.i (s.i + 1)).trans "
        "s.occupant i := if forward then s.i + 1 else s.i - 1 forward := forward }",
        "increment (s : State V) (v : V) : ℤ := (if s.occupant s.i = v then 1 else 0) - "
        "(if s.occupant (s.i + 1) = v then 1 else 0)",
        "∑ t ∈ Finset.range k, increment ((step G)^[t] s) v",
        "∃ (f : A ↪ C) (g : B ↪ C), Set.range f ∪ Set.range g = Set.univ ∧ "
        "(∀ x y, f x = g y ↔ x = a ∧ y = b) ∧ K = G.map f ⊔ H.map g",
        "NonEnsnaring G → NonEnsnaring H → IsWedge G H a b K → NonEnsnaring K",
    ):
        require(formula in s, f"Unexpected Statement.lean definition: {formula}")
    return numbers(s, r"def NonEnsnaring .*? := Fintype.card V = (\d+) ∨ "
                   r"\((\d+) ≤ Fintype.card V ∧ ∃ \(s : State V\) \(k : ℕ\) \(v : V\), "
                   r"(\d+) < k ∧ \(step G\)\^\[k\] s = s ∧ cumulativeCount G s k v ≠ (\d+)\)")


def edges(pairs):
    return sorted(tuple(sorted((a, b))) for a, b in pairs)


def check_factor(p, graph):
    n, = numbers(p, r"abbrev V9 := Fin (\d+)")
    mask, stride = numbers(p, r"def edge \(x y : V9\) : Bool := \(\((\d+) : ℕ\) >>> "
                             r"\((\d+)\*x.val \+ y.val\)\) % 2 == 1")
    require("def factor : SimpleGraph V9 where Adj x y := edge x y = true" in p
            and stride == n and mask < 1 << (n*n), "Nine.factor encoding")
    require(graph["mask"] == str(mask) and graph["vertices"] == list(range(n)), "factor vertices/mask")
    # Decode the whole matrix, including both triangles and the diagonal.
    adjacency = {(i, j) for i in range(n) for j in range(n) if mask >> (stride*i + j) & 1}
    require(all(i != j and (j, i) in adjacency for i, j in adjacency), "factor is not simple")
    require(edges(graph["edges"]) == sorted((i, j) for i, j in adjacency if i < j),
            "factor edges differ from Nine.edge")
    return n, adjacency


def check_orbit(p, trace, n, adjacency, thresholds):
    k, k_count, vertex, displacement = numbers(
        p, r"theorem orbit : \(step factor\)\^\[(\d+)\] initial = initial ∧ "
           r"cumulativeCount factor initial (\d+) (\d+) = (-?\d+) :=")
    require(k == k_count == trace["steps"] and vertex == trace["vertex"] and 0 <= vertex < n,
            "orbit parameters")
    require(f"initial, {k}, {vertex}, by decide, orbit.1" in p, "factor_winds witness")
    # Equiv.trans applies the second transposition to the first one's output.
    a, b, c, d, i = numbers(p, r"def initial : State V9 := ⟨\(Equiv.swap \((\d+) : V9\) "
                            r"(\d+)\).trans \(Equiv.swap (\d+) (\d+)\), (\d+), true⟩")
    slots = list(range(n))
    for x, y in ((a, b), (c, d)):
        slots = [{x: y, y: x}.get(v, v) for v in slots]
    forward = True
    pos = [0] * n
    neg = [0] * n

    def state():
        return dict(occupant=slots.copy(), i=i, forward=forward)

    def frame():
        # Nine.Matches reads occupants clockwise starting at the swap index.
        return " ".join(map(str, slots[i:] + slots[:i] + [i, str(forward).lower(),
                                                         pos[vertex], neg[vertex]]))

    initial = state()
    require(0 <= i < n and sorted(slots) == list(range(n)) and trace["initial"] == initial
            and f"def start : Frame := .mk {frame()} " in p, "Nine.start / initial")
    counts = trace["counts"]
    require(len(counts) == k + 1 and counts[0] == 0, "trace domain")
    for t in range(k):
        j = (i + 1) % n
        x, y = slots[i], slots[j]
        pos[x] += 1
        neg[y] += 1
        require(counts[t+1] == pos[vertex] - neg[vertex], f"cumulativeCount at {t+1}")
        forward ^= (x, y) in adjacency
        slots[i], slots[j] = y, x
        i = (i + (1 if forward else -1)) % n

    require(state() == initial == trace["final"], "full State did not return")
    require(f"theorem trace{k} : run {k} start = .mk {frame()} := by decide +kernel" in p
            and (pos[vertex], neg[vertex]) == (trace["positive"], trace["negative"]),
            "Nine.trace final frame and signed move counts")
    require(sum(pos) == sum(neg) == k and all((x-y) % n == 0 for x, y in zip(pos, neg)),
            "closed orbit conservation and integral turns")
    special, minimum, lower, zero = thresholds
    require(n != special and n >= minimum and k > lower == 0 and
            counts[-1] == displacement != zero == 0, "NonEnsnaring factor")
    require(trace["endpoint"] == [k, displacement] and trace["xlim"] == [0, k]
            and trace["ylim"][0] <= min(counts) <= max(counts) <= trace["ylim"][1],
            "endpoint or clipped trace")


def check_wedge(p, wedge, n, adjacency):
    size, = numbers(p, r"abbrev V17 := Fin (\d+)")
    require("def left : V9 ↪ V17 where toFun x := ⟨x.val, by omega⟩" in p, "Nine.left")
    test, root, shift = numbers(p, r"def right : V9 ↪ V17 where toFun x := ⟨if x.val = "
                               r"(\d+) then (\d+) else x.val \+ (\d+),")
    a, b = numbers(p, r"theorem wedge : IsWedge factor factor (\d+) (\d+) doubleGraph")
    require("def doubleGraph : SimpleGraph V17 := factor.map left ⊔ factor.map right" in p
            and a == b == test == root == 0, "Nine.doubleGraph gluing")
    left = list(range(n))
    right = [root if x == test else x + shift for x in left]
    require(len(set(left)) == len(set(right)) == n and set(left + right) == set(range(size)),
            "IsWedge injectivity and cover")
    require([(i, j) for i in left for j in left if left[i] == right[j]] == [(a, b)],
            "IsWedge intersection")
    # Translate the drawing's local signed IDs to Lean's Fin 17.
    labels = {-i: left[i] for i in left} | {i: right[i] for i in left}
    mapped = edges((labels[x], labels[y]) for x, y in wedge["edges"])
    expected = edges((embedding[x], embedding[y]) for embedding in (left, right)
                     for x, y in adjacency if x < y)
    require(mapped == expected and len(set(mapped)) == len(mapped), "IsWedge edge union")
    positions = {int(v): tuple(xy) for v, xy in wedge["positions"].items()}
    require(positions.keys() == labels.keys() and len(set(positions.values())) == size
            and positions[root] == (0, 0), "wedge positions")
    for v, (x, y) in positions.items():
        require(positions[-v] == (-x, y) and (v == 0 or v*x > 0)
                and wedge["xlim"][0] < x < wedge["xlim"][1]
                and wedge["ylim"][0] < y < wedge["ylim"][1], f"wedge position {v}")
    return positions


def decode_table(block, width):
    """Decode Cert.readN at every tail rank, using signed integers for differences."""
    planes = re.findall(r"pushPlane \(nat_lit (0x[0-9a-f]+)\)", block)
    require(len(planes) == 86, "expected 86 planes in a certificate table")
    packed = b"".join(int(x, 16).to_bytes(width // 8, "little") for x in planes)
    bits = np.unpackbits(np.frombuffer(packed, dtype=np.uint8), bitorder="little")
    bits = bits.reshape(86, width).astype(np.int16)
    # One six-bit raw quota, then two sets of eight five-bit potentials.
    quota = 32 - (1 << np.arange(6)) @ bits[:6]
    pots = bits[6:].reshape(16, 5, width)
    potentials = (1 << np.arange(5, dtype=np.int16)) @ pots
    return np.column_stack((quota, potentials.T)).astype(np.int16)


def check_certificate(source, n, adjacency):
    """Check Nine.localTest for every legal a, b, tail and direction."""
    require(n == 9, "Cert.witness is indexed by nine labels")
    # Cert.rankList is lexicographic. Removing the head leaves the same
    # relative order of the other eight labels for each choice of head.
    ranks = {t: j for j, t in enumerate(permutations(range(n - 1)))}
    rotation = [ranks[t[1:] + t[:1]] for t in ranks]
    tables = {}
    for layout, head, block in re.findall(
            r"noncomputable def ([FR])(\d+) : Nat → Nat :=\n((?:  pushPlane .*\n)+)  fun _ => 0",
            source):
        tables[layout, int(head)] = decode_table(block, len(ranks))
    require(len(tables) == 2 * n, "missing certificate layouts")
    for head in range(n):
        table = tables["F", head]
        quota = table[:, 0]
        require(np.all((quota >= int(head == 0)) & (quota <= 32)), f"quota at head {head}")
        require(np.array_equal(tables["R", head], table[rotation]), f"tail rotation at head {head}")

    width = factorial(n - 2)

    def face(a, b, forward):
        # facing a b t f reads a,b,t forward and b,t,a backward.
        head, other = (a, b) if forward else (b, a)
        start = (other - int(head < other)) * width
        rows = tables["F" if forward else "R", head][start:start + width]
        q = rows[:, 0]
        return q, ((q < 32) | (head == 0), q > 0), rows[:, 1:]

    moves = 0
    for a, b in permutations(range(n), 2):
        # Coordinate zero is identically zero for both pot and flux.
        flux = [int(a == u and b == 0) - int(a == 0 and b == u) for u in range(1, n)]
        for f in (False, True):
            g = f if (a, b) in adjacency else not f  # Nine.revDir
            p, allowed_p, before = face(a, b, f)
            q, allowed_q, after = face(b, a, g)
            require(len(p) == len(q) == width and
                    np.all(q - p == int(b == 0 and g) - int(a == 0 and f)),
                    f"localTest quota for {a}, {b}, {f}")
            for cut, start in enumerate((0, 8)):
                keep = allowed_p[cut] & allowed_q[cut]
                delta = after[keep, start:start+8] - before[keep, start:start+8]
                require(np.all(delta == flux), f"localTest flux for {a}, {b}, {f}, cut {cut}")
            moves += len(p)
    require(moves == 2 * factorial(n), "incomplete localTest coverage")
    return moves


def check_render(data, positions):
    """Tie the verified JSON to the plotted artists and the two saved exports."""
    with TemporaryDirectory() as directory:
        out = Path(directory)
        fig = make_figures.main(out)
        for name in ("figures_data.json", "figures_manifest.json", "fig1.png", "fig1.pdf"):
            saved, rendered = (path.joinpath(name).read_bytes() for path in (HERE, out))
            if name.endswith(".pdf"):
                # Matplotlib timestamps each PDF at export.
                saved, rendered = (re.sub(rb"/CreationDate \([^)]*\)", b"", pdf)
                                   for pdf in (saved, rendered))
            require(saved == rendered, f"{name} differs from the current rendering")

    left, right = fig.axes
    trace = data["trace"]
    points = np.column_stack((np.arange(trace["steps"] + 1), trace["counts"]))
    require(np.array_equal(left.lines[1].get_xydata(), points) and
            np.array_equal(left.lines[2].get_xydata(), [trace["endpoint"]]),
            "plotted displacement trace or endpoint")
    nodes = [tuple(xy) for artist in right.collections if isinstance(artist, PathCollection)
             for xy in artist.get_offsets()]
    labels = [(label.get_position(), label.get_text()) for label in right.texts]
    require(sorted(nodes) == sorted(positions.values()) and
            sorted(labels) == sorted((xy, str(abs(v))) for v, xy in positions.items()),
            "plotted wedge nodes or local labels")
    segments = edges((tuple(x), tuple(y)) for artist in right.collections
                     if isinstance(artist, LineCollection) for x, y in artist.get_segments())
    require(segments == edges((positions[x], positions[y]) for x, y in data["wedge"]["edges"]),
            "plotted wedge edges")


def main():
    checks = []
    try:
        thresholds = check_statement()
        checks.append("Statement.lean dynamics, NonEnsnaring and IsWedge")
        proof = (ROOT / "Proof.lean").read_text(encoding="utf-8")
        p = compact(proof.partition("namespace Cert")[0])
        data = json.loads((HERE / "figures_data.json").read_text(encoding="utf-8"))["fig1"]
        n, adjacency = check_factor(p, data["factor"])
        checks.append(f"Nine.factor: {n} vertices, {len(adjacency) // 2} edges")
        trace = data["trace"]
        check_orbit(p, trace, n, adjacency, thresholds)
        checks.append(f"Nine.orbit: {trace['steps']} swaps, full return, "
                      f"displacement {trace['positive'] - trace['negative']}")
        positions = check_wedge(p, data["wedge"], n, adjacency)
        checks.append(f"Nine.wedge: {len(positions)} vertices, {len(data['wedge']['edges'])} edges")
        moves = check_certificate(proof, n, adjacency)
        checks.append(f"Nine.localTest: quota and both potential laws on {moves} directed moves")
        check_render(data, positions)
        checks.append("fig1 plotted points, labels, edges, manifest, PNG and PDF")
    except Exception as exc:
        print(json.dumps({"ok": False, "checks": checks, "error": f"{type(exc).__name__}: {exc}"}))
        return 1
    print(json.dumps({"ok": True, "checks": checks}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
