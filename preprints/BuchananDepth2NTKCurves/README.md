# A depth gap for ReLU tangent kernels on spherical arcs

Slopped this one out in Lean 4 with Astra 6.3. Below are the Lean files, the short PDF writeup, and how to re-check it yourself.

- Problem: Depth-Two vs. Deep ReLU NTK Separation for Separating Low-Dimensional Curves on the Sphere
- Source: Tingran Wang, Sam Buchanan, Dar Gilboa, and John Wright (2021), Deep Networks Provably Classify Data on Curves, NeurIPS 2021 / arXiv:2107.14 (https://arxiv.org/abs/2107.14324)
- Area: Harmonic Analysis / Geometric Deep Learning Theory
- Outcome: proof
- Lean 4 check: compiles cleanly with 0 `sorry`, 44 lemmas, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and passes `lake env leanchecker`
- Writeup check: PDF (4 pages) checked against the Lean statement and proof
- Figure check: computed figures checked against the Lean definitions and inspected visually
- Statement SHA-256: `ab9f967de4651694e8289fe2e930bc0bfe44f66c33e87aaad2c63485afe917fb`

## Files

- Paper PDF: [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/BuchananDepth2NTKCurves/paper.pdf) ([direct download](https://github.com/crab-wise/math/releases/download/proof-BuchananDepth2NTKCurves/paper.pdf))
- LaTeX source: [main.tex](https://github.com/crab-wise/math/blob/main/preprints/BuchananDepth2NTKCurves/main.tex)
- Lean folder: [lean/](https://github.com/crab-wise/math/tree/main/preprints/BuchananDepth2NTKCurves/lean)
- Statement: [lean/Statement.lean](https://github.com/crab-wise/math/blob/main/preprints/BuchananDepth2NTKCurves/lean/Statement.lean)
- Proof: [lean/Proof.lean](https://github.com/crab-wise/math/blob/main/preprints/BuchananDepth2NTKCurves/lean/Proof.lean)
- Standalone Lean tarball: [lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-BuchananDepth2NTKCurves/lean_package.tar.gz)
- GitHub Release: [proof-BuchananDepth2NTKCurves](https://github.com/crab-wise/math/releases/tag/proof-BuchananDepth2NTKCurves)

## Summary

We construct pairs of smooth antipodal arcs on the unit three-sphere with uniformly bounded length and geodesic curvature and with minimum angle tending to zero. Four points on one arc sum to zero, which rules out a unit-margin separator in the reproducing kernel Hilbert space of the depth-two homogeneous ReLU neural tangent kernel. At depth three an explicit cubic separates the arcs with unit margin and norm at most 16 times pi squared divided by the minimum angle.

## Run it yourself

Grab the Lean tarball from the release above, unpack it, and run `./verify.sh`.
