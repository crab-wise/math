# A uniform bound for extending partial isometries

Slopped this one out in Lean 4 with Astra 6.3. Below are the Lean files, the short PDF writeup, and how to re-check it yourself.

- Problem: Finite vs. Infinite Blow-Up for Weakly Ultrahomogeneous Metric Extensions (Bubeck-Sellke Sec. 5)
- Source: S. Bubeck, N. Buchbinder, C. Coester, and M. Sellke, Metrical Service Systems with Transformations, ITCS 2021 / arXiv:2009.08266 (Open Problem 2 / Sec. 5) (https://arxiv.org/abs/2009.08266)
- Area: Metric Geometry / Structural Combinatorics (math.MG, cs.DS)
- Outcome: proof
- Lean 4 check: compiles cleanly with 0 `sorry`, 21 lemmas, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and passes `lake env leanchecker`
- Writeup check: PDF (4 pages) checked against the Lean statement and proof
- Figure check: computed figures checked against the Lean definitions and inspected visually
- Statement SHA-256: `c0ccfc9dd737035026a35f576b70da0064b01c7434f8a71912090b336e8dfcfc`

## Files

- Paper PDF: [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/MetricIsometryBlowup/paper.pdf) ([direct download](https://github.com/crab-wise/math/releases/download/proof-MetricIsometryBlowup/paper.pdf))
- LaTeX source: [main.tex](https://github.com/crab-wise/math/blob/main/preprints/MetricIsometryBlowup/main.tex)
- Lean folder: [lean/](https://github.com/crab-wise/math/tree/main/preprints/MetricIsometryBlowup/lean)
- Statement: [lean/Statement.lean](https://github.com/crab-wise/math/blob/main/preprints/MetricIsometryBlowup/lean/Statement.lean)
- Proof: [lean/Proof.lean](https://github.com/crab-wise/math/blob/main/preprints/MetricIsometryBlowup/lean/Proof.lean)
- Standalone Lean tarball: [lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-MetricIsometryBlowup/lean_package.tar.gz)
- GitHub Release: [proof-MetricIsometryBlowup](https://github.com/crab-wise/math/releases/tag/proof-MetricIsometryBlowup)

## Summary

Every n-point metric space embeds isometrically in a finite space of size bounded solely in terms of n, in which every partial isometry of the original space extends to a global isometry. This answers the finiteness question of Bubeck, Buchbinder, Coester, and Sellke (without giving an explicit quantitative formula for the bound). We decompose the metric into a positive linear combination of integer pseudometrics from a finite list depending only on n. Each summand preserves all equalities between the original distances, so partial isometries extend coordinatewise on a weighted product.

## External Lean dependencies and credit

- [AllThoseEPPA (Matej Konecny)](https://github.com/shulda/lean_all_those_eppa_classes) (pinned commit `cd358cde844d`): External Lake dependency (Lean 4.34.1) providing AllThoseEPPA.IntegerMetric.eppa (Hubicka-Konecny-Nesetril integer-metric EPPA theorem). Zero lines of AllThoseEPPA source code are copied into this repo or tarball.

## Run it yourself

Grab the Lean tarball from the release above, unpack it, and run `./verify.sh`.
