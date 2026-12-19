# Manuscript map

Total verified preprints: 2

## A uniform bound for extending partial isometries (`MetricIsometryBlowup`)

- **Original problem:** Finite vs. Infinite Blow-Up for Weakly Ultrahomogeneous Metric Extensions (Bubeck-Sellke Sec. 5)
- **Source:** S. Bubeck, N. Buchbinder, C. Coester, and M. Sellke, Metrical Service Systems with Transformations, ITCS 2021 / arXiv:2009.08266 (Open Problem 2 / Sec. 5) (https://arxiv.org/abs/2009.08266)
- **Result:** positive (4p PDF, 21 Lean lemmas, 0 sorry)
- **Statement SHA-256:** `c0ccfc9dd737035026a35f576b70da0064b01c7434f8a71912090b336e8dfcfc`
- **Links:** [folder](https://github.com/crab-wise/math/tree/main/preprints/MetricIsometryBlowup) | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/MetricIsometryBlowup/paper.pdf) | [lean/](https://github.com/crab-wise/math/tree/main/preprints/MetricIsometryBlowup/lean) | [release](https://github.com/crab-wise/math/releases/tag/proof-MetricIsometryBlowup) | [lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-MetricIsometryBlowup/lean_package.tar.gz)

Every n-point metric space embeds isometrically in a finite space of size bounded solely in terms of n, in which every partial isometry of the original space extends to a global isometry. This answers the finiteness question of Bubeck, Buchbinder, Coester, and Sellke (without giving an explicit quantitative formula for the bound). We decompose the metric into a positive linear combination of integer pseudometrics from a finite list depending only on n. Each summand preserves all equalities between the original distances, so partial isometries extend coordinatewise on a weighted product.

## An ensnaring wedge of two non-ensnaring graphs (`WedgeWinding`)

- **Original problem:** Does gluing two non-ensnaring graphs at one vertex preserve nonzero winding?
- **Source:** Defant and Liu, Homology in Combinatorial Refraction Billiards, arXiv:2502.06013v2 (2025), Conjecture 5.3 and Proposition 2.4 (https://arxiv.org/abs/2502.06013)
- **Result:** counterexample (3p PDF, 102 Lean lemmas, 0 sorry)
- **Statement SHA-256:** `91187d506955cde168b4f650e64ef85379289c9f63392a2a036489935cb53842`
- **Links:** [folder](https://github.com/crab-wise/math/tree/main/preprints/WedgeWinding) | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/WedgeWinding/paper.pdf) | [lean/](https://github.com/crab-wise/math/tree/main/preprints/WedgeWinding/lean) | [release](https://github.com/crab-wise/math/releases/tag/proof-WedgeWinding) | [lean_package.tar.xz](https://github.com/crab-wise/math/releases/download/proof-WedgeWinding/lean_package.tar.xz)

We disprove Conjecture 5.3 of Defant and Liu on combinatorial refraction billiards. A vertex of a nine-vertex graph makes eight net turns during a return, yet gluing two copies at a single vertex forces all winding numbers to vanish. The order in which the two copies interleave prevents either projection from completing a cycle with nonzero winding.
