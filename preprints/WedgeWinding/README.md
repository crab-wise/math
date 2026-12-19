# An ensnaring wedge of two non-ensnaring graphs

Slopped this one out in Lean 4 with Astra 6.3. Below are the Lean files, the short PDF writeup, and how to re-check it yourself.

- Problem: Does gluing two non-ensnaring graphs at one vertex preserve nonzero winding?
- Source: Defant and Liu, Homology in Combinatorial Refraction Billiards, arXiv:2502.06013v2 (2025), Conjecture 5.3 and Proposition 2.4 (https://arxiv.org/abs/2502.06013)
- Area: Graph theory / Finite permutation dynamics
- Outcome: counterexample
- Lean 4 check: compiles cleanly with 0 `sorry`, 102 lemmas, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and passes `lake env leanchecker`
- Writeup check: PDF (3 pages) checked against the Lean statement and proof
- Figure check: computed figures checked against the Lean definitions and inspected visually
- Statement SHA-256: `91187d506955cde168b4f650e64ef85379289c9f63392a2a036489935cb53842`

## Files

- Paper PDF: [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/WedgeWinding/paper.pdf) ([direct download](https://github.com/crab-wise/math/releases/download/proof-WedgeWinding/paper.pdf))
- LaTeX source: [main.tex](https://github.com/crab-wise/math/blob/main/preprints/WedgeWinding/main.tex)
- Lean folder: [lean/](https://github.com/crab-wise/math/tree/main/preprints/WedgeWinding/lean)
- Statement: [lean/Statement.lean](https://github.com/crab-wise/math/blob/main/preprints/WedgeWinding/lean/Statement.lean)
- Proof: [lean/Proof.lean](https://github.com/crab-wise/math/blob/main/preprints/WedgeWinding/lean/Proof.lean)
- Standalone Lean tarball: [lean_package.tar.xz](https://github.com/crab-wise/math/releases/download/proof-WedgeWinding/lean_package.tar.xz)
- GitHub Release: [proof-WedgeWinding](https://github.com/crab-wise/math/releases/tag/proof-WedgeWinding)

## Summary

We disprove Conjecture 5.3 of Defant and Liu on combinatorial refraction billiards. A vertex of a nine-vertex graph makes eight net turns during a return, yet gluing two copies at a single vertex forces all winding numbers to vanish. The order in which the two copies interleave prevents either projection from completing a cycle with nonzero winding.

## Run it yourself

Grab the Lean tarball from the release above, unpack it, and run `./verify.sh`.
