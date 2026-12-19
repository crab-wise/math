# An ensnaring wedge of two non-ensnaring graphs

- **Problem:** Does gluing two non-ensnaring graphs at one vertex preserve nonzero winding?
- **Source:** Defant and Liu, Homology in Combinatorial Refraction Billiards, arXiv:2502.06013v2 (2025), Conjecture 5.3 and Proposition 2.4 (https://arxiv.org/abs/2502.06013)
- **Domain:** Graph theory / Finite permutation dynamics
- **Result:** counterexample
- **Lean 4 verification:** 0 sorry, 102 lemmas, standard axioms only (propext, Classical.choice, Quot.sound), independent `leanchecker` replay passed
- **PDF-vs-Lean check:** PASS (3 pages)
- **Statement SHA-256:** `91187d506955cde168b4f650e64ef85379289c9f63392a2a036489935cb53842`

## Files

- **Paper PDF:** [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/WedgeWinding/paper.pdf) ([direct download](https://github.com/crab-wise/math/releases/download/proof-WedgeWinding/paper.pdf))
- **LaTeX source:** [main.tex](https://github.com/crab-wise/math/blob/main/preprints/WedgeWinding/main.tex)
- **Lean 4 folder:** [lean/](https://github.com/crab-wise/math/tree/main/preprints/WedgeWinding/lean)
- **Lean statement:** [lean/Statement.lean](https://github.com/crab-wise/math/blob/main/preprints/WedgeWinding/lean/Statement.lean)
- **Lean proof:** [lean/Proof.lean](https://github.com/crab-wise/math/blob/main/preprints/WedgeWinding/lean/Proof.lean)
- **Packaged Lean 4 archive (standalone `verify.sh`):** [lean_package.tar.xz](https://github.com/crab-wise/math/releases/download/proof-WedgeWinding/lean_package.tar.xz)
- **Release page:** [proof-WedgeWinding](https://github.com/crab-wise/math/releases/tag/proof-WedgeWinding)

## Abstract

We disprove Conjecture 5.3 of Defant and Liu on combinatorial refraction billiards. A vertex of a nine-vertex graph makes eight net turns during a return, yet gluing two copies at a single vertex forces all winding numbers to vanish. The order in which the two copies interleave prevents either projection from completing a cycle with nonzero winding.

## Reproduce locally

Download and extract the packaged Lean 4 archive from the release above, then run `./verify.sh`.
