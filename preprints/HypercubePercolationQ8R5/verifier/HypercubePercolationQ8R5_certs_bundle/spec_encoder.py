#!/usr/bin/env python3
"""Frozen hypercube bootstrap percolation encoder and SAT witness checker.

Witness JSON has one key: "seeds" lists distinct zero-based vertex IDs, or
"assignment" lists one signed DIMACS literal per variable (optional final 0).
Integer-valued fractions written as "p/q" are also exact. Vertex IDs use the
binary coordinates of the cube, with coordinate 0 the least significant bit.

Variables start at 1. Allocate seeds by vertex, then incoming parents by
(destination, coordinate), then ranks by (vertex, bit), all in ascending
order. Sequential counter and comparison variables follow these blocks.
"""

import argparse
import json
import re
import sys
from collections import deque
from fractions import Fraction
from itertools import combinations, count
from pathlib import Path
from typing import NamedTuple


class Cube(NamedTuple):
    d: int
    r: int
    k: int

    @property
    def n(self):
        return 1 << self.d


def reject_number(token):
    raise ValueError(f"non-integer JSON number: {token}")


def unique_keys(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON key: {key!r}")
        obj[key] = value
    return obj


def parse_json(text):
    return json.loads(text, parse_float=reject_number, parse_constant=reject_number,
                      object_pairs_hook=unique_keys)


def load_cube():
    spec = parse_json(Path(__file__).resolve().with_name("ProblemSpec.json").read_text("utf-8"))
    if not isinstance(spec, dict) or spec.get("verifier_mode") != "sat_lrat":
        raise ValueError("expected a sat_lrat specification")
    p = spec.get("spec_params")
    if not isinstance(p, dict) or p.get("problem_kind") != "hypercube_bootstrap_percolation_sat":
        raise ValueError("expected hypercube bootstrap percolation parameters")
    fields = ("dimension_d", "threshold_r", "target_seed_size", "num_vertices")
    if any(type(p.get(key)) is not int for key in fields):
        raise ValueError("cube parameters must be JSON integers")
    d, r, k, n = (p[key] for key in fields)
    if not (1 <= r <= d and 0 <= k <= n and n == 1 << d):
        raise ValueError("inconsistent cube parameters")
    if (p.get("encoding") != f"directed_parent_{d}bit_rank_acyclic_iff"
            or p.get("cardinality_encoding") != f"sequential_counter_le_{k}"):
        raise ValueError("unsupported encoding")
    if (spec.get("allow_counterexample") is not True or p.get("accept_sat_witness") is not True
            or p.get("accept_unsat_lrat_cake_lpr") is not True):
        raise ValueError("unexpected certificate policy")
    return Cube(d, r, k)


class Encoding:
    def __init__(self, cube):
        self.cube = cube
        ids = count(1)

        def block(size):
            return tuple(next(ids) for _ in range(size))

        self.seed = block(cube.n)
        self.parent = [block(cube.d) for _ in self.seed]
        self.rank = [block(cube.d) for _ in self.seed]
        self.prefix = [block(min(i, cube.k)) for i in range(cube.n)]
        self.less = [[block(cube.d) for _ in row] for row in self.parent]
        self.nvars = next(ids) - 1

    def counter_clauses(self):
        # At least j+1 seeds strictly before v forces prefix[v][j].
        # Forward implications suffice: exact prefix counts always extend
        # a legal seed set, and a (k+1)st seed violates the overflow clause.
        for v, seed in enumerate(self.seed):
            before = self.prefix[v]
            if v >= self.cube.k:
                yield (-seed, -before[-1]) if before else (-seed,)
            if v + 1 == self.cube.n:
                break
            for j, bit in enumerate(self.prefix[v + 1]):
                if j < len(before):
                    yield (-before[j], bit)
                yield (-seed, -before[j - 1], bit) if j else (-seed, bit)

    def clauses(self):
        yield from self.counter_clauses()
        for v, incoming in enumerate(self.parent):
            # Every (d-r+1)-subset must contain a selected parent of a nonseed.
            for subset in combinations(incoming, self.cube.d - self.cube.r + 1):
                yield (self.seed[v], *subset)
            for i, parent in enumerate(incoming):
                u = v ^ (1 << i)
                less = self.less[v][i]
                # Compare low bits first. Adding a more significant bit
                # gives majority(!x, y, previous_less), with initial false.
                for j, z in enumerate(less):
                    a, b = -self.rank[u][j], self.rank[v][j]
                    if j == 0:
                        yield (-z, a)
                        yield (-z, b)
                        yield (z, -a, -b)
                    else:
                        for s, t in combinations((a, b, less[j - 1]), 2):
                            yield (-s, -t, z)
                            yield (s, t, -z)
                yield (-parent, less[-1])

    def emit(self, path):
        size = sum(1 for _ in self.clauses())
        with path.open("w", encoding="ascii", newline="\n") as out:
            out.write(f"p cnf {self.nvars} {size}\n")
            for clause in self.clauses():
                out.write(" ".join(map(str, clause)) + " 0\n")

    def extend(self, times):
        """Construct the true variables for a percolating set using round ranks."""
        true = set()
        seen = 0
        for v, time in enumerate(times):
            true.update(self.prefix[v][:seen])
            if time == 0:
                true.add(self.seed[v])
                seen += 1
            for j, bit in enumerate(self.rank[v]):
                if time & (1 << j):
                    true.add(bit)
            for i, parent in enumerate(self.parent[v]):
                other = times[v ^ (1 << i)]
                if other < time:
                    true.add(parent)
                for j, bit in enumerate(self.less[v][i]):
                    mask = (1 << (j + 1)) - 1
                    if (other & mask) < (time & mask):
                        true.add(bit)
        return true


def infection_times(cube, seeds):
    """FIFO processing counts each infected neighbor once, in round order."""
    times = [-1] * cube.n
    hits = [0] * cube.n
    queue = deque(seeds)
    for v in seeds:
        times[v] = 0
    while queue:
        u = queue.popleft()
        for i in range(cube.d):
            v = u ^ (1 << i)
            if times[v] == -1:
                hits[v] += 1
                if hits[v] == cube.r:
                    times[v] = times[u] + 1
                    queue.append(v)
    if -1 in times:
        raise ValueError(f"percolation stopped with {times.count(-1)} uninfected vertices")
    return times


def integer(value):
    if type(value) is int:
        return value
    if isinstance(value, str) and re.fullmatch(r"-?[0-9]+/[1-9][0-9]*", value):
        q = Fraction(value)
        if q.denominator == 1:
            return q.numerator
    raise ValueError("expected an exact integer vertex ID or signed literal")


def check_witness(enc, data):
    if not isinstance(data, dict) or data.keys() not in ({"seeds"}, {"assignment"}):
        raise ValueError("provide exactly one of seeds or assignment")
    key, values = next(iter(data.items()))
    if not isinstance(values, list):
        raise ValueError(f"{key} must be an array")
    cube = enc.cube
    if key == "seeds":
        seeds = [integer(v) for v in values]
        if len(set(seeds)) != len(seeds) or any(v < 0 or v >= cube.n for v in seeds):
            raise ValueError(f"seed IDs must be distinct and in [0, {cube.n - 1}]")
        true = None
    else:
        literals = [integer(x) for x in values]
        if literals and literals[-1] == 0:
            literals.pop()
        if len(literals) != enc.nvars or set(map(abs, literals)) != set(range(1, enc.nvars + 1)):
            raise ValueError(f"expected one signed literal for each of {enc.nvars} variables")
        true = {x for x in literals if x > 0}
        seeds = [v for v, bit in enumerate(enc.seed) if bit in true]

    if len(seeds) > cube.k:
        raise ValueError(f"{len(seeds)} seeds exceed the limit of {cube.k}")
    times = infection_times(cube, seeds)
    if true is None:
        true = enc.extend(times)
    for index, clause in enumerate(enc.clauses(), 1):
        if not any((abs(lit) in true) == (lit > 0) for lit in clause):
            raise ValueError(f"assignment violates clause {index}")
    return f"{len(seeds)} seeds infected all {cube.n} vertices in {max(times)} rounds"


def toy_sat(clauses):
    """Exhaustive branching with unit propagation for tiny self-checks only."""
    if not clauses:
        return True
    shortest = min(clauses, key=len)
    if not shortest:
        return False
    choices = (shortest[0],) if len(shortest) == 1 else (shortest[0], -shortest[0])
    for lit in choices:
        rest = [tuple(x for x in c if x != -lit) for c in clauses if lit not in c]
        if toy_sat(rest):
            return True
    return False


def self_check():
    # On a square one seed suffices for r=1. For r=2 a pair must be opposite.
    for r, k in ((1, 0), (1, 1), (2, 2)):
        enc = Encoding(Cube(2, r, k))
        clauses = list(enc.clauses())
        for mask in range(16):
            seeds = [v for v in range(4) if mask & (1 << v)]
            expected = len(seeds) == 1 and r == k == 1 or r == 2 and mask in (6, 9)
            fixed = [(x if v in seeds else -x,) for v, x in enumerate(enc.seed)]
            if toy_sat(clauses + fixed) != expected:
                raise AssertionError(f"CNF mismatch for {enc.cube}, seeds {seeds}")
            try:
                check_witness(enc, {"seeds": seeds})
            except ValueError:
                accepted = False
            else:
                accepted = True
            if accepted != expected:
                raise AssertionError(f"witness mismatch for {enc.cube}, seeds {seeds}")

    enc = Encoding(Cube(3, 1, 1))
    times = infection_times(enc.cube, [0])
    if times != [v.bit_count() for v in range(8)]:
        raise AssertionError("wrong infection rounds")
    check_witness(enc, parse_json('{"seeds":["0/1"]}'))
    true = enc.extend(times)
    model = [i if i in true else -i for i in range(1, enc.nvars + 1)]
    check_witness(enc, {"assignment": model + [0]})
    model[-1] *= -1
    for bad in ({"assignment": model}, {"assignment": model[:-1]}, {"seeds": [True]},
                {"seeds": [8]}, {"seeds": [-1]}, {"seeds": ["1/2"]}, {"seeds": [0, 0]},
                {"seeds": [0], "threshold_r": 0}, {}):
        try:
            check_witness(enc, bad)
        except ValueError:
            continue
        raise AssertionError(f"accepted malformed or false witness: {bad}")
    for text in ('{"seeds":[0.0]}', '[1e2]', '[NaN]', '[Infinity]', '{"seeds":[],"seeds":[0]}'):
        try:
            parse_json(text)
        except ValueError:
            continue
        raise AssertionError(f"accepted invalid JSON input: {text}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--emit-cnf", type=Path, metavar="OUT.cnf")
    group.add_argument("--check-witness", type=Path, metavar="WITNESS.json")
    group.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    try:
        cube = load_cube()
        if args.self_check:
            self_check()
            print("self-check passed")
        elif args.emit_cnf is not None:
            Encoding(cube).emit(args.emit_cnf)
        else:
            data = parse_json(args.check_witness.read_text("utf-8"))
            reason = check_witness(Encoding(cube), data)
            print(json.dumps({"valid": True, "reason": reason}))
        return 0
    except (OSError, ValueError, RecursionError, OverflowError, AssertionError) as exc:
        if args.check_witness is not None:
            print(json.dumps({"valid": False, "reason": str(exc)}))
        else:
            print(f"error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
