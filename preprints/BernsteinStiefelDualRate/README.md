# Strong Convexity and Linear Convergence Rate of Manifold Muon Dual Ascent on the Stiefel Manifold

Slopped this one out in Lean 4 with Astra 6.3. Below are the Lean files, the short PDF writeup, and how to re-check it yourself.

- Problem: Strong Convexity and Linear Convergence Rate of Manifold Muon Dual Ascent on the Stiefel Manifold
- Source: Jeremy Bernstein (Sep 2025), Modular Manifolds, Thinking Machines Lab: Connectionism (https://thinkingmachines.ai/blog/modular-manifolds/, D (https://thinkingmachines.ai/blog/modular-manifolds/)
- Area: Matrix Analysis / Convex Optimization
- Outcome: proof
- Lean 4 check: compiles cleanly with 0 `sorry`, 84 lemmas, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and passes `lake env leanchecker`
- Writeup check: PDF (4 pages) checked against the Lean statement and proof
- Figure check: computed figures checked against the Lean definitions and inspected visually
- Statement SHA-256: `cd409a902eed953422dfdc8757a365dddacb1913cf9801cb728dcf7e9022be17`

## Files

- Paper PDF: [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/BernsteinStiefelDualRate/paper.pdf) ([direct download](https://github.com/crab-wise/math/releases/download/proof-BernsteinStiefelDualRate/paper.pdf))
- LaTeX source: [main.tex](https://github.com/crab-wise/math/blob/main/preprints/BernsteinStiefelDualRate/main.tex)
- Lean folder: [lean/](https://github.com/crab-wise/math/tree/main/preprints/BernsteinStiefelDualRate/lean)
- Statement: [lean/Statement.lean](https://github.com/crab-wise/math/blob/main/preprints/BernsteinStiefelDualRate/lean/Statement.lean)
- Proof: [lean/Proof.lean](https://github.com/crab-wise/math/blob/main/preprints/BernsteinStiefelDualRate/lean/Proof.lean)
- Standalone Lean tarball: [lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-BernsteinStiefelDualRate/lean_package.tar.gz)
- GitHub Release: [proof-BernsteinStiefelDualRate](https://github.com/crab-wise/math/releases/tag/proof-BernsteinStiefelDualRate)

## Summary

Let W have orthonormal columns and suppose (I - WW^T)G has least singular value sigma > 0. Manifold Muon dual ascent converges linearly for every constant step 0 < alpha < sigma/2. The nuclear norm objective has a globally Lipschitz gradient with constant 4/sigma but admits no global quadratic growth bound. At a minimizer, a rotation plane of a skew block of the polar factor gives a dimension-independent lower bound on the local strong convexity modulus. The bound is attained in dimension two. We also identify the sharp local one-step factor from the Hessian spectrum.

## Run it yourself

Grab the Lean tarball from the release above, unpack it, and run `./verify.sh`.
