"""Reproduce the successful reverse deletion trial and replay it synchronously."""
import json
import sys

VERTICES = set(range(256))
NEIGHBORS = [{v ^ (1 << i) for i in range(8)} for v in range(256)]


def draws():
    # State at the start of trial 15929 of compute/reverse.cpp.
    state = 12106904202511962349
    mask = (1 << 64) - 1
    while True:
        state ^= (state << 13) & mask
        state ^= state >> 7
        state ^= (state << 17) & mask
        yield (state >> 24) & ((1 << 32) - 1)


def construct():
    # First remove weights 8, 7 and 6 in descending order.
    active = {v for v in VERTICES if v.bit_count() <= 5}
    odd = {v for v in active if v.bit_count() % 2}
    random_bits = draws()
    while len(odd) > 61:
        # Reservoir sampling among eligible odd vertices of least degree.
        pivot, best, ties = None, 9, 0
        for v in sorted(odd):
            degree = len(NEIGHBORS[v] & active)
            if not 5 <= degree <= best:
                continue
            if degree < best:
                best, ties = degree, 0
            ties += 1
            if next(random_bits) * ties < (1 << 32):
                pivot = v
        if pivot is None:
            raise ValueError("No eligible odd vertex")
        odd.remove(pivot)
        active.remove(pivot)
        for u in NEIGHBORS[pivot] & active:
            if len(NEIGHBORS[u] & active) == 5:
                active.remove(u)
    return sorted(odd)


def replay(seeds):
    infected = set(seeds)
    counts = [len(infected)]
    while infected != VERTICES:
        wave = {v for v in VERTICES - infected
                if len(NEIGHBORS[v] & infected) >= 5}
        if not wave:
            raise ValueError("Infection stopped before reaching every vertex")
        infected.update(wave)
        counts.append(len(wave))
    return counts


if __name__ == "__main__":
    seeds = construct()
    print("New infections from round 0", *replay(seeds), file=sys.stderr)
    print(json.dumps({"seeds": seeds}, separators=(",", ":")))
