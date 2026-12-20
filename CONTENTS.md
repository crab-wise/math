# All problems

13 problems solved so far.

## A depth gap for ReLU tangent kernels on spherical arcs (`BuchananDepth2NTKCurves`)

- Problem: Depth-Two vs. Deep ReLU NTK Separation for Separating Low-Dimensional Curves on the Sphere
- Source: Tingran Wang, Sam Buchanan, Dar Gilboa, and John Wright (2021), Deep Networks Provably Classify Data on Curves, NeurIPS 2021 / arXiv:2107.14 (https://arxiv.org/abs/2107.14324)
- Outcome: proof (4-page PDF, 44 Lean lemmas, 0 sorry)
- Statement SHA-256: `ab9f967de4651694e8289fe2e930bc0bfe44f66c33e87aaad2c63485afe917fb`
- Links: [folder](https://github.com/crab-wise/math/tree/main/preprints/BuchananDepth2NTKCurves) | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/BuchananDepth2NTKCurves/paper.pdf) | [lean/](https://github.com/crab-wise/math/tree/main/preprints/BuchananDepth2NTKCurves/lean) | [release](https://github.com/crab-wise/math/releases/tag/proof-BuchananDepth2NTKCurves) | [lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-BuchananDepth2NTKCurves/lean_package.tar.gz)

We construct pairs of smooth antipodal arcs on the unit three-sphere with uniformly bounded length and geodesic curvature and with minimum angle tending to zero. Four points on one arc sum to zero, which rules out a unit-margin separator in the reproducing kernel Hilbert space of the depth-two homogeneous ReLU neural tangent kernel. At depth three an explicit cubic separates the arcs with unit margin and norm at most 16 times pi squared divided by the minimum angle.

## Strong Convexity and Linear Convergence Rate of Manifold Muon Dual Ascent on the Stiefel Manifold (`BernsteinStiefelDualRate`)

- Problem: Strong Convexity and Linear Convergence Rate of Manifold Muon Dual Ascent on the Stiefel Manifold
- Source: Jeremy Bernstein (Sep 2025), Modular Manifolds, Thinking Machines Lab: Connectionism (https://thinkingmachines.ai/blog/modular-manifolds/, D (https://thinkingmachines.ai/blog/modular-manifolds/)
- Outcome: proof (4-page PDF, 84 Lean lemmas, 0 sorry)
- Statement SHA-256: `cd409a902eed953422dfdc8757a365dddacb1913cf9801cb728dcf7e9022be17`
- Links: [folder](https://github.com/crab-wise/math/tree/main/preprints/BernsteinStiefelDualRate) | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/BernsteinStiefelDualRate/paper.pdf) | [lean/](https://github.com/crab-wise/math/tree/main/preprints/BernsteinStiefelDualRate/lean) | [release](https://github.com/crab-wise/math/releases/tag/proof-BernsteinStiefelDualRate) | [lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-BernsteinStiefelDualRate/lean_package.tar.gz)

Let W have orthonormal columns and suppose (I - WW^T)G has least singular value sigma > 0. Manifold Muon dual ascent converges linearly for every constant step 0 < alpha < sigma/2. The nuclear norm objective has a globally Lipschitz gradient with constant 4/sigma but admits no global quadratic growth bound. At a minimizer, a rotation plane of a skew block of the polar factor gives a dimension-independent lower bound on the local strong convexity modulus. The bound is attained in dimension two. We also identify the sharp local one-step factor from the Hessian spectrum.

## Global Convergence of Alternating Projections Between the Stiefel Manifold and Its Tangent Space (`CesistaStiefelAltProj`)

- Problem: Global Convergence of Alternating Projections Between the Stiefel Manifold and Its Tangent Space
- Source: Franz Louis Cesista (2025), Heuristic Solutions for Steepest Descent on the Stiefel Manifold, leloykun.github.io/ponder/steepest-descent-sti (https://leloykun.github.io/ponder/steepest-descent-stiefel/)
- Outcome: proof (2-page PDF, 42 Lean lemmas, 0 sorry)
- Statement SHA-256: `e0eb02907306a38cb16b4ae5bc0574f1519af423ca141e7a040bc44e3ba3525f`
- Links: [folder](https://github.com/crab-wise/math/tree/main/preprints/CesistaStiefelAltProj) | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/CesistaStiefelAltProj/paper.pdf) | [lean/](https://github.com/crab-wise/math/tree/main/preprints/CesistaStiefelAltProj/lean) | [release](https://github.com/crab-wise/math/releases/tag/proof-CesistaStiefelAltProj) | [lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-CesistaStiefelAltProj/lean_package.tar.gz)

Fix a tangent space of the real Stiefel manifold of m by n matrices, where m and n are positive integers and m is at least twice n. Starting from any point of the manifold, alternate orthogonal projection onto this tangent space with taking the polar factor. If every tangent projection has full column rank, the orbit has finite length and converges to a single point of the intersection. The component perpendicular to the columns of the base point gives a cubic bound on singular values above one. A trace identity controls those below one, and the fourth root of the squared distance to the tangent space bounds the remaining length up to a constant.

## When a constant rule beats the nearest-mean classifier (`RobeyTriangleRobustOpt`)

- Problem: Optimal l_2-Robust Classifier for Balanced Gaussian Means on an Equilateral Triangle
- Source: Edgar Dobriban, Hamed Hassani, David Hong, and Alexander Robey (2023), Provable Tradeoffs in Adversarially Robust Classification, IEEE Trans (https://arxiv.org/abs/2006.05161)
- Outcome: counterexample (2-page PDF, 7 Lean lemmas, 0 sorry)
- Statement SHA-256: `dfe360088769d6c6c715f1bf7dac907132f5d685ac110fa52b2188b507241fd7`
- Links: [folder](https://github.com/crab-wise/math/tree/main/preprints/RobeyTriangleRobustOpt) | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/RobeyTriangleRobustOpt/paper.pdf) | [lean/](https://github.com/crab-wise/math/tree/main/preprints/RobeyTriangleRobustOpt/lean) | [release](https://github.com/crab-wise/math/releases/tag/proof-RobeyTriangleRobustOpt) | [lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-RobeyTriangleRobustOpt/lean_package.tar.gz)

Three equally likely planar Gaussian classes have identity covariance and means at the vertices of an equilateral triangle on the unit circle. From any point less than 4 units from the origin, a Euclidean perturbation of length at most 5 can reach any vertex. Markov's inequality then gives the nearest-mean rule an adversarial risk of at least 13/16, while a constant rule has risk 2/3. This gap of at least 7/48 disproves the unrestricted form of Conjecture D.1 of Dobriban, Hassani, Hong and Robey.

## Global Optimality of Linear Interval Classifiers for Three-Class Collinear Gaussians Under ℓ₂ Adversaries (`RobeyThreeClassInterval`)

- Problem: Global Optimality of Linear Interval Classifiers for Three-Class Collinear Gaussians Under l_2 Adversaries
- Source: Edgar Dobriban, Hamed Hassani, David Hong, and Alexander Robey (2023), Provable Tradeoffs in Adversarially Robust Classification, IEEE Trans (https://arxiv.org/abs/2006.05161)
- Outcome: proof (3-page PDF, 52 Lean lemmas, 0 sorry)
- Statement SHA-256: `dc5567898899a7c4e7ce95779dad69556c3b669aebe885cde533475677c07f5f`
- Links: [folder](https://github.com/crab-wise/math/tree/main/preprints/RobeyThreeClassInterval) | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/RobeyThreeClassInterval/paper.pdf) | [lean/](https://github.com/crab-wise/math/tree/main/preprints/RobeyThreeClassInterval/lean) | [release](https://github.com/crab-wise/math/releases/tag/proof-RobeyThreeClassInterval) | [lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-RobeyThreeClassInterval/lean_package.tar.gz)

For three Gaussian classes with collinear means and identity covariance, a linear interval rule minimizes adversarial error among all measurable classifiers. This proves Conjecture 5.2 of Dobriban, Hassani, Hong and Robey for arbitrary priors and every positive Euclidean attack radius less than half the minimum distance between means. On each line parallel to the line of means, we put the labels of safe points in order without moving the points, reducing the required separation or decreasing any point's prior-weighted density.

## Zero-Leakage Cross-Cohort Molecular Endotyping & Clinical-Trial Pathway Stratification Across 793 Blood & Salivary Transcriptomes (Discover GSE140161+GSE51092 -> Held-Out GSE66795, GSE84844 & GSE173808) (`SjogrensMolecularEndotypes`)

- Problem: Zero-Leakage Cross-Cohort Molecular Endotyping & Clinical-Trial Pathway Stratification Across 793 Blood & Salivary Transcriptomes (Discover GSE140161+GSE51092 -> Held-Out GSE66795, GSE84844 & GSE173808)
- Source: NCBI GEO GSE140161 (French ASSESS, n=351), GSE51092 (OMRF, n=222) -> Held-Out GSE66795 (UKPSSR fatigue, n=160), GSE84844 (ESSDAI/SSA/IgG, n=60), GSE173808 (salivary IHC %CD45/focus score/ESSDAI, n=114) + Open Targets MONDO_0010030 (https://www.ncbi.nlm.nih.gov/geo/query/acc.cgi?acc=GSE140161)
- Outcome: audited_molecular_endotyping (6-page PDF, 0 Lean lemmas, 0 sorry)
- Statement SHA-256: ``
- Links: [folder](https://github.com/crab-wise/math/tree/main/preprints/SjogrensMolecularEndotypes) | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/SjogrensMolecularEndotypes/paper.pdf) | [verifier/](https://github.com/crab-wise/math/tree/main/preprints/SjogrensMolecularEndotypes/verifier) | [release](https://github.com/crab-wise/math/releases/tag/proof-SjogrensMolecularEndotypes) | [SjogrensMolecularEndotypes_omics_bundle.tar.gz](https://github.com/crab-wise/math/releases/download/proof-SjogrensMolecularEndotypes/SjogrensMolecularEndotypes_omics_bundle.tar.gz)

## Unbiased Proteome-Wide Plasma cis-pQTL Mendelian Randomization, Cross-Biobank Replication & Salivary Colocalization in Sjogren's Disease (UKB-PPP 2,045 Proteins -> FinnGen R12 + MVP) (`SjogrensUKBPPPProteomeMR`)

- Problem: Unbiased Proteome-Wide Plasma cis-pQTL Mendelian Randomization, Cross-Biobank Replication & Salivary Colocalization in Sjogren's Disease (UKB-PPP 2,045 Proteins -> FinnGen R12 + MVP)
- Source: UKB-PPP Sun et al. Nature 2023 (n=54,219, ST10/ST14/ST15) + FinnGen R12 M13_SJOGREN + MVP EUR GCST90478853 + EBI eQTL Catalogue GTEx v8 Salivary/Blood + Open Targets MONDO_0010030 (https://doi.org/10.1038/s41586-023-06592-6)
- Outcome: audited_unbiased_genetic_screen (4-page PDF, 0 Lean lemmas, 0 sorry)
- Statement SHA-256: ``
- Links: [folder](https://github.com/crab-wise/math/tree/main/preprints/SjogrensUKBPPPProteomeMR) | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/SjogrensUKBPPPProteomeMR/paper.pdf) | [verifier/](https://github.com/crab-wise/math/tree/main/preprints/SjogrensUKBPPPProteomeMR/verifier) | [release](https://github.com/crab-wise/math/releases/tag/proof-SjogrensUKBPPPProteomeMR) | [SjogrensUKBPPPProteomeMR_genetics_bundle.tar.xz](https://github.com/crab-wise/math/releases/download/proof-SjogrensUKBPPPProteomeMR/SjogrensUKBPPPProteomeMR_genetics_bundle.tar.xz)

## Formal Z3/SMT Consistency Synthesis & Universal Combination-Therapy Inference Across 10 Phase 2/3 Sjogren's Clinical Trials (54-Node IFN-BAFF-CD40-BTK-FcRn-JAK-Epithelial Network) (`SjogrensClinicalSynthesisZ3`)

- Problem: Formal Z3/SMT Consistency Synthesis & Universal Combination-Therapy Inference Across 10 Phase 2/3 Sjogren's Clinical Trials (54-Node IFN-BAFF-CD40-BTK-FcRn-JAK-Epithelial Network)
- Source: Phase 2/3 Sjogren's Clinical Trial Record (NEPTUNUS-1/2 Ianalumab, OASIZ-301 Dazodalibep, TWINSS Iscalimab, Telitacicept Ph2/3, DAHLIAS Nipocalimab, LOUiSSe Remibrutinib, TEARS/TRACTISS Rituximab, ASAP-III Abatacept, TRIPSS Anti-TNF, ETAP Tocilizumab) (https://doi.org/10.1038/s41591-024-03009-3)
- Outcome: formal_z3_clinical_synthesis (2-page PDF, 0 Lean lemmas, 0 sorry)
- Statement SHA-256: ``
- Links: [folder](https://github.com/crab-wise/math/tree/main/preprints/SjogrensClinicalSynthesisZ3) | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/SjogrensClinicalSynthesisZ3/paper.pdf) | [verifier/](https://github.com/crab-wise/math/tree/main/preprints/SjogrensClinicalSynthesisZ3/verifier) | [release](https://github.com/crab-wise/math/releases/tag/proof-SjogrensClinicalSynthesisZ3) | [SjogrensClinicalSynthesisZ3_z3_bundle.tar.gz](https://github.com/crab-wise/math/releases/download/proof-SjogrensClinicalSynthesisZ3/SjogrensClinicalSynthesisZ3_z3_bundle.tar.gz)

## An explicit log-concave counterexample to the Gaussian completely monotone conjecture at order 15 (`GCMLogConcaveExplicit`)

- Problem: An explicit log-concave counterexample to the Gaussian completely monotone conjecture at order 15
- Source: 
- Outcome: proof (4-page PDF, 0 Lean lemmas, 0 sorry)
- Statement SHA-256: ``
- Links: [folder](https://github.com/crab-wise/math/tree/main/preprints/GCMLogConcaveExplicit) | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/GCMLogConcaveExplicit/paper.pdf) | [verifier/](https://github.com/crab-wise/math/tree/main/preprints/GCMLogConcaveExplicit/verifier) | [release](https://github.com/crab-wise/math/releases/tag/proof-GCMLogConcaveExplicit)

## Minimal interventions and CD40 blockade in a Boolean model of B-cell terminal differentiation (`SjogrensBCellDiffZ3`)

- Problem: Minimal interventions and CD40 blockade in a Boolean model of B-cell terminal differentiation
- Source: Mendez & Mendoza (2016), PLoS Comput Biol, DOI 10.1371/journal.pcbi.1004696 (Biodivine id-022 / CellCollective #2394) (https://doi.org/10.1371/journal.pcbi.1004696)
- Outcome: formal_z3_model_audit (4-page PDF, 0 Lean lemmas, 0 sorry)
- Statement SHA-256: ``
- Links: [folder](https://github.com/crab-wise/math/tree/main/preprints/SjogrensBCellDiffZ3) | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/SjogrensBCellDiffZ3/paper.pdf) | [verifier/](https://github.com/crab-wise/math/tree/main/preprints/SjogrensBCellDiffZ3/verifier) | [release](https://github.com/crab-wise/math/releases/tag/proof-SjogrensBCellDiffZ3) | [SjogrensBCellDiffZ3_z3_bundle.tar.gz](https://github.com/crab-wise/math/releases/download/proof-SjogrensBCellDiffZ3/SjogrensBCellDiffZ3_z3_bundle.tar.gz)

With antigen, CD40 ligand and IL-21 present and IL-2 and IL-4 absent, the Mendez-Mendoza model has a unique fixed point with Blimp1 and XBP1 active. CD40 blockade leaves both active because ERK still suppresses Pax5 and Bcl6. Among interventions on at most three targets, exactly three pairs and eighteen triples are inclusion-minimal ways to eliminate all pathogenic minimal trap spaces while retaining a healthy one. None of four prespecified perturbations reduces the pathogenic trap count, a measure that cannot establish clinical benefit in Sjogren's disease.

## A minimum 5-neighbor percolating set in the 8-cube (`HypercubePercolationQ8R5`)

- Problem: A minimum 5-neighbor percolating set in the 8-cube
- Source: 
- Outcome: counterexample (3-page PDF, 0 Lean lemmas, 0 sorry)
- Statement SHA-256: ``
- Links: [folder](https://github.com/crab-wise/math/tree/main/preprints/HypercubePercolationQ8R5) | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/HypercubePercolationQ8R5/paper.pdf) | [verifier/](https://github.com/crab-wise/math/tree/main/preprints/HypercubePercolationQ8R5/verifier) | [release](https://github.com/crab-wise/math/releases/tag/proof-HypercubePercolationQ8R5)

## An ensnaring wedge of two non-ensnaring graphs (`WedgeWinding`)

- Problem: Does gluing two non-ensnaring graphs at one vertex preserve nonzero winding?
- Source: Defant and Liu, Homology in Combinatorial Refraction Billiards, arXiv:2502.06013v2 (2025), Conjecture 5.3 and Proposition 2.4 (https://arxiv.org/abs/2502.06013)
- Outcome: counterexample (3-page PDF, 102 Lean lemmas, 0 sorry)
- Statement SHA-256: `91187d506955cde168b4f650e64ef85379289c9f63392a2a036489935cb53842`
- Links: [folder](https://github.com/crab-wise/math/tree/main/preprints/WedgeWinding) | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/WedgeWinding/paper.pdf) | [lean/](https://github.com/crab-wise/math/tree/main/preprints/WedgeWinding/lean) | [release](https://github.com/crab-wise/math/releases/tag/proof-WedgeWinding) | [lean_package.tar.xz](https://github.com/crab-wise/math/releases/download/proof-WedgeWinding/lean_package.tar.xz)

We disprove Conjecture 5.3 of Defant and Liu on combinatorial refraction billiards. A vertex of a nine-vertex graph makes eight net turns during a return, yet gluing two copies at a single vertex forces all winding numbers to vanish. The order in which the two copies interleave prevents either projection from completing a cycle with nonzero winding.

## A uniform bound for extending partial isometries (`MetricIsometryBlowup`)

- Problem: Finite vs. Infinite Blow-Up for Weakly Ultrahomogeneous Metric Extensions (Bubeck-Sellke Sec. 5)
- Source: S. Bubeck, N. Buchbinder, C. Coester, and M. Sellke, Metrical Service Systems with Transformations, ITCS 2021 / arXiv:2009.08266 (Open Problem 2 / Sec. 5) (https://arxiv.org/abs/2009.08266)
- Outcome: proof (4-page PDF, 21 Lean lemmas, 0 sorry)
- Statement SHA-256: `c0ccfc9dd737035026a35f576b70da0064b01c7434f8a71912090b336e8dfcfc`
- Links: [folder](https://github.com/crab-wise/math/tree/main/preprints/MetricIsometryBlowup) | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/MetricIsometryBlowup/paper.pdf) | [lean/](https://github.com/crab-wise/math/tree/main/preprints/MetricIsometryBlowup/lean) | [release](https://github.com/crab-wise/math/releases/tag/proof-MetricIsometryBlowup) | [lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-MetricIsometryBlowup/lean_package.tar.gz)

Every n-point metric space embeds isometrically in a finite space of size bounded solely in terms of n, in which every partial isometry of the original space extends to a global isometry. This answers the finiteness question of Bubeck, Buchbinder, Coester, and Sellke (without giving an explicit quantitative formula for the bound). We decompose the metric into a positive linear combination of integer pseudometrics from a finite list depending only on n. Each summand preserves all equalities between the original distances, so partial isometries extend coordinatewise on a weighted product.
