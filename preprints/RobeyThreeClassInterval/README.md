# Global Optimality of Linear Interval Classifiers for Three-Class Collinear Gaussians Under ℓ₂ Adversaries

Slopped this one out in Lean 4 with Astra 6.3. Below are the Lean files, the short PDF writeup, and how to re-check it yourself.

- Problem: Global Optimality of Linear Interval Classifiers for Three-Class Collinear Gaussians Under l_2 Adversaries
- Source: Edgar Dobriban, Hamed Hassani, David Hong, and Alexander Robey (2023), Provable Tradeoffs in Adversarially Robust Classification, IEEE Trans (https://arxiv.org/abs/2006.05161)
- Area: Gaussian Isoperimetry / Robust Statistical Decision Theory
- Outcome: proof
- Lean 4 check: compiles cleanly with 0 `sorry`, 52 lemmas, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and passes `lake env leanchecker`
- Writeup check: PDF (3 pages) checked against the Lean statement and proof
- Figure check: computed figures checked against the Lean definitions and inspected visually
- Statement SHA-256: `dc5567898899a7c4e7ce95779dad69556c3b669aebe885cde533475677c07f5f`

## Files

- Paper PDF: [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/RobeyThreeClassInterval/paper.pdf) ([direct download](https://github.com/crab-wise/math/releases/download/proof-RobeyThreeClassInterval/paper.pdf))
- LaTeX source: [main.tex](https://github.com/crab-wise/math/blob/main/preprints/RobeyThreeClassInterval/main.tex)
- Lean folder: [lean/](https://github.com/crab-wise/math/tree/main/preprints/RobeyThreeClassInterval/lean)
- Statement: [lean/Statement.lean](https://github.com/crab-wise/math/blob/main/preprints/RobeyThreeClassInterval/lean/Statement.lean)
- Proof: [lean/Proof.lean](https://github.com/crab-wise/math/blob/main/preprints/RobeyThreeClassInterval/lean/Proof.lean)
- Standalone Lean tarball: [lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-RobeyThreeClassInterval/lean_package.tar.gz)
- GitHub Release: [proof-RobeyThreeClassInterval](https://github.com/crab-wise/math/releases/tag/proof-RobeyThreeClassInterval)

## Summary

For three Gaussian classes with collinear means and identity covariance, a linear interval rule minimizes adversarial error among all measurable classifiers. This proves Conjecture 5.2 of Dobriban, Hassani, Hong and Robey for arbitrary priors and every positive Euclidean attack radius less than half the minimum distance between means. On each line parallel to the line of means, we put the labels of safe points in order without moving the points, reducing the required separation or decreasing any point's prior-weighted density.

## Run it yourself

Grab the Lean tarball from the release above, unpack it, and run `./verify.sh`.
