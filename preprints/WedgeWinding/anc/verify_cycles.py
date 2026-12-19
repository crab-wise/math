#!/usr/bin/env python3
"""Exhaustive cycle check on all 9! = 362,880 words of the 9-vertex counterexample graph G."""

from itertools import permutations
missing = {1,2,4,5,12,13,23,34,35,36,37,45,67,78}
seen = set()
cycles = nonzero = 0
for start in permutations(range(9)):
    if start in seen: continue
    p, d, h, H, C = start, 1, 0, [], [0]*9
    while p not in seen:
        seen.add(p)
        x, y = p[0], p[d]
        H.append((h,x))
        if y == 0: C[x] += d
        if x == 0: C[y] -= d
        h -= (x == 0 and d == 1)
        if 10*min(x,y) + max(x,y) in missing:
            p = (x,) + p[2:] + (y,) if d == 1 else (x,y) + p[1:-1]
        else:
            p = (y,x) + p[2:] if d == 1 else (y,) + p[1:-1] + (x,)
            d = -d
        h += (p[0] == 0 and d == -1)
    assert (p,d,h) == (start,1,0)
    cycles += 1
    top = 32 if any(x == 0 for t,x in H) else 31
    m = max(t for t,x in H)
    Q = [(top + t - m, x) for t,x in H]
    assert all((x == 0) <= q <= 32 for q,x in Q)
    if any(C):
        nonzero += 1
        assert {0,32} <= {q for q,x in Q if x != 0}
assert (len(seen), cycles, nonzero) == (362880, 15832, 8)
print("OK: verified 362,880 words, 15,832 cycles, 8 nonzero cycles.")
