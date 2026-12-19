"""Rebuild the Q8 certificate figures, including the cross-dimension comparison.

The eight-dimensional seeds come from the SAT witness named by the verifier.
For the comparison only, reproduce percolating sets in the other dimensions
by reverse deletion, then check every set by forward synchronous infection.
The upper endpoints are constructive bounds, not claims of optimality.
"""
from hashlib import sha256
import json
from math import ceil, comb
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.lines import Line2D
from matplotlib.patches import Rectangle
import numpy as np


OUT = Path(__file__).resolve().parent
DISCOVERY = OUT.parent
INK, MUTED, GRID = "#152e41", "#476175", "#d7e1e6"
SEED, BLUE = "#ce4a14", "#195d88"
WAVE = LinearSegmentedColormap.from_list(
    "infection", ["#0ba793", "#117da0", "#27508a", "#3e1b60"]
)


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def replay(d, r, seeds):
    """Compute infection times. Update all newly eligible vertices together."""
    n = 1 << d
    assert len(seeds) == len(set(seeds)) and all(0 <= v < n for v in seeds)
    neighbors = np.arange(n)[:, None] ^ (1 << np.arange(d))
    times = np.full(n, -1, dtype=int)
    times[seeds] = 0
    t = 0
    while np.any(times < 0):
        hits = (times[neighbors] >= 0).sum(axis=1)
        wave = (times < 0) & (hits >= r)
        assert wave.any(), f"Percolation stalled in dimension {d}"
        t += 1
        times[wave] = t
    # At every nonseed vertex, precisely the r-th earliest neighbor
    # determines the first eligible round, including simultaneous ties.
    nonseed = times > 0
    threshold_time = np.sort(times[neighbors[nonseed]], axis=1)[:, r - 1]
    assert np.array_equal(times[nonseed], threshold_time + 1)
    return times


def certificate():
    manifest = read(DISCOVERY / "manifest.json")
    work = Path(manifest["work_dir"])
    spec_path = work / manifest["spec_filename"]
    spec = read(spec_path)
    frozen = read(work / "FROZEN_MANIFEST.json")
    assert sha256(spec_path.read_bytes()).hexdigest() == frozen["spec_only_sha256"]
    candidate = read(work / manifest["candidate_filename"])
    assert candidate["problem_id"] == spec["id"] and candidate["status"] == "sat"
    p = spec["spec_params"]
    d, r = p["dimension_d"], p["threshold_r"]
    assert (d, r) == (8, 5) and p["num_vertices"] == 1 << d
    seeds = read(work / candidate["artifact"])["seeds"]
    assert len(seeds) == candidate["minimum"] == p["target_seed_size"]
    assert len(seeds) == p["morrison_noel_lower_bound"]
    times = replay(d, r, seeds)
    assert times.max() == candidate["infection_rounds"] == 18
    rounds = [np.flatnonzero(times == t).tolist() for t in range(times.max() + 1)]
    assert rounds == read(work / "compute/rounds.json")
    return d, r, times


def lower_bound(d, r):
    # Morrison & Noel, Theorem 1.3, https://arxiv.org/pdf/1506.04686
    # Evaluate the rational expression before taking the integer ceiling.
    numerator = r * 2**(r - 1) + sum(
        j * 2**(j - 1) * comb(d - j - 1, r - j) for j in range(1, r)
    )
    assert numerator == sum((r - j) * comb(d, j) for j in range(r))
    return ceil(Fraction(numerator, r))


def comparison_seeds(d, r):
    """Generalize attempt/search.py to find constructive upper bounds.

    Remove weights above r from the top down. Then remove a minimum-degree
    eligible odd vertex, deleting each adjacent even vertex as it reaches
    degree r. The remaining odd vertices infect the remaining evens, after
    which the deletions can be undone. The constants are reproducible trial
    identifiers for tie breaking, never vertex counts or plotted values.
    """
    ball = [v for v in range(1 << d) if v.bit_count() <= r]
    odd = [v for v in ball if v.bit_count() % 2]
    if d == r:
        return odd  # Every even vertex has all d neighbors in this set.
    state = {6: 1, 7: 50, 9: 268, 10: 117307, 11: 62105, 12: 55842}[d]
    neighbors = {v: [v ^ (1 << i) for i in range(d)
                     if (v ^ (1 << i)).bit_count() <= r] for v in ball}
    degree = {v: len(neighbors[v]) for v in ball}
    # Keep the currently eligible odd vertices in buckets by degree.
    buckets = [[] for _ in range(d + 1)]
    position = {}

    def insert(v):
        bucket = buckets[degree[v]]
        position[v] = len(bucket)
        bucket.append(v)

    def remove(v):
        bucket = buckets[degree[v]]
        i = position[v]
        bucket[i] = bucket[-1]
        position[bucket[i]] = i
        bucket.pop()

    for v in odd:
        insert(v)
    while any(buckets[r:]):
        choices = next(b for b in buckets[r:] if b)
        # Reproduce the trial's deterministic xorshift32 tie breaking.
        state ^= (state << 13) & 0xffffffff
        state ^= state >> 17
        state ^= (state << 5) & 0xffffffff
        v = choices[(state * len(choices)) >> 32]
        remove(v)
        degree[v] = -1
        for u in neighbors[v]:
            degree[u] -= 1
            if degree[u] == r:
                for w in neighbors[u]:
                    if degree[w] >= r:
                        remove(w)
                    degree[w] -= 1
                    if degree[w] >= r:
                        insert(w)
    return [v for v in odd if degree[v] >= 0]


def comparison(d, r, times):
    bounds = {}
    for dim in range(r, 13):
        run = times if dim == d else replay(dim, r, comparison_seeds(dim, r))
        lower = lower_bound(dim, r)
        upper = int(np.count_nonzero(run == 0))
        assert lower <= upper and len(run) == 1 << dim
        bounds[dim] = lower, upper
    assert bounds[d][0] == bounds[d][1]
    return bounds
