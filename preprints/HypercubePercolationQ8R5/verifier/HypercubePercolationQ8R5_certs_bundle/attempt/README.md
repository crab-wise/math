# Exact value of m(Q₈, 5)

The minimum is **61**. The Morrison–Noel bound given in the problem supplies
the lower bound of 61. For the matching upper bound, use the 61 distinct
integers in `witness.json` as eight-bit vertex labels, including leading zeros.

From the workspace root, verify the certificate and reproduce it independently.

```sh
python3 spec_encoder.py --check-witness attempt/witness.json
python3 attempt/search.py | cmp - attempt/witness.json
```

The first command checks percolation and verifies every clause of the frozen
encoding. The second reconstructs the seeds from the successful trial of the
reverse deletion search. It prints the synchronous infection counts to stderr
and compares its JSON output with the certificate.

## Construction

Remove vertices of weights 8, 7 and 6 in that order. Each has at least six
neighbors of smaller weight still present. Next, repeatedly remove an odd
vertex of minimum current degree among those with degree at least five.
Whenever an even vertex drops to degree five, remove it immediately. Even
vertices have no edges to one another, so these removals preserve the degree
of every other even vertex.

The saved trial reaches 61 remaining odd vertices. Seed just these vertices.
Every remaining even vertex has at least five neighbors among the seeds.
Once these even vertices are infected, reinsert the removed vertices in
reverse order. Each has at least five neighbors that were present when it was
removed, hence are infected by the time it is reinserted. This proves full
infection.

## Synchronous check

Counting only neighbors infected in earlier rounds gives the following numbers
of newly infected vertices, starting with the seeds in round zero.

```text
61 41 2 5 4 8 4 8 8 15 11 18 15 14 12 13 9 6 2
```

These counts total 256. Full infection occurs at round 18.
