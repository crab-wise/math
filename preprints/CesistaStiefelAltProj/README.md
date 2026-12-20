# Global Convergence of Alternating Projections Between the Stiefel Manifold and Its Tangent Space

Slopped this one out in Lean 4 with Astra 6.3. Below are the Lean files, the short PDF writeup, and how to re-check it yourself.

- Problem: Global Convergence of Alternating Projections Between the Stiefel Manifold and Its Tangent Space
- Source: Franz Louis Cesista (2025), Heuristic Solutions for Steepest Descent on the Stiefel Manifold, leloykun.github.io/ponder/steepest-descent-sti (https://leloykun.github.io/ponder/steepest-descent-stiefel/)
- Area: Matrix Analysis / Riemannian Optimization / Dynamical Systems
- Outcome: proof
- Lean 4 check: compiles cleanly with 0 `sorry`, 42 lemmas, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and passes `lake env leanchecker`
- Writeup check: PDF (2 pages) checked against the Lean statement and proof
- Figure check: computed figures checked against the Lean definitions and inspected visually
- Statement SHA-256: `e0eb02907306a38cb16b4ae5bc0574f1519af423ca141e7a040bc44e3ba3525f`

## Files

- Paper PDF: [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/CesistaStiefelAltProj/paper.pdf) ([direct download](https://github.com/crab-wise/math/releases/download/proof-CesistaStiefelAltProj/paper.pdf))
- LaTeX source: [main.tex](https://github.com/crab-wise/math/blob/main/preprints/CesistaStiefelAltProj/main.tex)
- Lean folder: [lean/](https://github.com/crab-wise/math/tree/main/preprints/CesistaStiefelAltProj/lean)
- Statement: [lean/Statement.lean](https://github.com/crab-wise/math/blob/main/preprints/CesistaStiefelAltProj/lean/Statement.lean)
- Proof: [lean/Proof.lean](https://github.com/crab-wise/math/blob/main/preprints/CesistaStiefelAltProj/lean/Proof.lean)
- Standalone Lean tarball: [lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-CesistaStiefelAltProj/lean_package.tar.gz)
- GitHub Release: [proof-CesistaStiefelAltProj](https://github.com/crab-wise/math/releases/tag/proof-CesistaStiefelAltProj)

## Summary

Fix a tangent space of the real Stiefel manifold of m by n matrices, where m and n are positive integers and m is at least twice n. Starting from any point of the manifold, alternate orthogonal projection onto this tangent space with taking the polar factor. If every tangent projection has full column rank, the orbit has finite length and converges to a single point of the intersection. The component perpendicular to the columns of the base point gives a cubic bound on singular values above one. A trace identity controls those below one, and the fourth root of the squared distance to the tangent space bounds the remaining length up to a constant.

## Run it yourself

Grab the Lean tarball from the release above, unpack it, and run `./verify.sh`.
