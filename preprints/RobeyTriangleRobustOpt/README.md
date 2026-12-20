# When a constant rule beats the nearest-mean classifier

Slopped this one out in Lean 4 with Astra 6.3. Below are the Lean files, the short PDF writeup, and how to re-check it yourself.

- Problem: Optimal l_2-Robust Classifier for Balanced Gaussian Means on an Equilateral Triangle
- Source: Edgar Dobriban, Hamed Hassani, David Hong, and Alexander Robey (2023), Provable Tradeoffs in Adversarially Robust Classification, IEEE Trans (https://arxiv.org/abs/2006.05161)
- Area: Gaussian Isoperimetry / Geometric Probability / Robust Learning Theory
- Outcome: counterexample
- Lean 4 check: compiles cleanly with 0 `sorry`, 7 lemmas, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and passes `lake env leanchecker`
- Writeup check: PDF (2 pages) checked against the Lean statement and proof
- Figure check: computed figures checked against the Lean definitions and inspected visually
- Statement SHA-256: `dfe360088769d6c6c715f1bf7dac907132f5d685ac110fa52b2188b507241fd7`

## Files

- Paper PDF: [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/RobeyTriangleRobustOpt/paper.pdf) ([direct download](https://github.com/crab-wise/math/releases/download/proof-RobeyTriangleRobustOpt/paper.pdf))
- LaTeX source: [main.tex](https://github.com/crab-wise/math/blob/main/preprints/RobeyTriangleRobustOpt/main.tex)
- Lean folder: [lean/](https://github.com/crab-wise/math/tree/main/preprints/RobeyTriangleRobustOpt/lean)
- Statement: [lean/Statement.lean](https://github.com/crab-wise/math/blob/main/preprints/RobeyTriangleRobustOpt/lean/Statement.lean)
- Proof: [lean/Proof.lean](https://github.com/crab-wise/math/blob/main/preprints/RobeyTriangleRobustOpt/lean/Proof.lean)
- Standalone Lean tarball: [lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-RobeyTriangleRobustOpt/lean_package.tar.gz)
- GitHub Release: [proof-RobeyTriangleRobustOpt](https://github.com/crab-wise/math/releases/tag/proof-RobeyTriangleRobustOpt)

## Summary

Three equally likely planar Gaussian classes have identity covariance and means at the vertices of an equilateral triangle on the unit circle. From any point less than 4 units from the origin, a Euclidean perturbation of length at most 5 can reach any vertex. Markov's inequality then gives the nearest-mean rule an adversarial risk of at least 13/16, while a constant rule has risk 2/3. This gap of at least 7/48 disproves the unrestricted form of Conjecture D.1 of Dobriban, Hassani, Hong and Robey.

## Run it yourself

Grab the Lean tarball from the release above, unpack it, and run `./verify.sh`.
