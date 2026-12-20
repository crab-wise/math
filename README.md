# Math

Just slopping it up in Lean 4 with Astra 6.3. This repo holds the math problems the robot managed to prove or break, along with the Lean files, computed figures, and short PDF writeups.

Before anything lands in [`preprints/`](preprints/), it has to compile cleanly with `lake build` (0 `sorry`, standard axioms only) or its standalone verifier, pass an independent replay, match the PDF statement and figures against the checked code, and clear a quick prior-art search. The writeups are surely a bit rough on my part, and the checked files are the source of truth. If someone already solved one of these or got there first, all credit goes to them.

## What's in here

- [`preprints/`](preprints/) has one folder per problem: `paper.pdf`, `main.tex`, `figures/`, helper scripts, and the browsable code under `lean/` (or `verifier/`).
- [`CONTENTS.md`](CONTENTS.md) lists each problem with its short summary, check stats, and links.
- [`history.md`](history.md) tracks what was added and when.
- Each problem also has a GitHub Release with direct downloads for `paper.pdf`, a standalone verification tarball, and the TeX source zip.

## Results (6)

| Problem | Area | Result | PDF | Code & tarball | Original paper |
|---|---|---|---|---|---|
| [Formal Z3/SMT Consistency Synthesis & Universal Combination-Therapy Inference Across 10 Phase 2/3 Sjogren's Clinical Trials (54-Node IFN-BAFF-CD40-BTK-FcRn-JAK-Epithelial Network)](https://github.com/crab-wise/math/tree/main/preprints/SjogrensClinicalSynthesisZ3) | Sjogren's Disease | formal_z3_clinical_synthesis | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/SjogrensClinicalSynthesisZ3/paper.pdf) | [verifier/](https://github.com/crab-wise/math/tree/main/preprints/SjogrensClinicalSynthesisZ3/verifier) ([SjogrensClinicalSynthesisZ3_z3_bundle.tar.gz](https://github.com/crab-wise/math/releases/download/proof-SjogrensClinicalSynthesisZ3/SjogrensClinicalSynthesisZ3_z3_bundle.tar.gz)) | [paper](https://doi.org/10.1038/s41591-024-03009-3) |
| [An explicit log-concave counterexample to the Gaussian completely monotone conjecture at order 15](https://github.com/crab-wise/math/tree/main/preprints/GCMLogConcaveExplicit) | Exact Certs | proof | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/GCMLogConcaveExplicit/paper.pdf) | [verifier/](https://github.com/crab-wise/math/tree/main/preprints/GCMLogConcaveExplicit/verifier) | - |
| [Minimal interventions and CD40 blockade in a Boolean model of B-cell terminal differentiation](https://github.com/crab-wise/math/tree/main/preprints/SjogrensBCellDiffZ3) | Sjogren's Disease | formal_z3_model_audit | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/SjogrensBCellDiffZ3/paper.pdf) | [verifier/](https://github.com/crab-wise/math/tree/main/preprints/SjogrensBCellDiffZ3/verifier) ([SjogrensBCellDiffZ3_z3_bundle.tar.gz](https://github.com/crab-wise/math/releases/download/proof-SjogrensBCellDiffZ3/SjogrensBCellDiffZ3_z3_bundle.tar.gz)) | [paper](https://doi.org/10.1371/journal.pcbi.1004696) |
| [A minimum 5-neighbor percolating set in the 8-cube](https://github.com/crab-wise/math/tree/main/preprints/HypercubePercolationQ8R5) | Exact Certs | counterexample | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/HypercubePercolationQ8R5/paper.pdf) | [verifier/](https://github.com/crab-wise/math/tree/main/preprints/HypercubePercolationQ8R5/verifier) | - |
| [An ensnaring wedge of two non-ensnaring graphs](https://github.com/crab-wise/math/tree/main/preprints/WedgeWinding) | math.CO | counterexample | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/WedgeWinding/paper.pdf) | [lean/](https://github.com/crab-wise/math/tree/main/preprints/WedgeWinding/lean) ([lean_package.tar.xz](https://github.com/crab-wise/math/releases/download/proof-WedgeWinding/lean_package.tar.xz)) | [arXiv](https://arxiv.org/abs/2502.06013) |
| [A uniform bound for extending partial isometries](https://github.com/crab-wise/math/tree/main/preprints/MetricIsometryBlowup) | math.MG | proof | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/MetricIsometryBlowup/paper.pdf) | [lean/](https://github.com/crab-wise/math/tree/main/preprints/MetricIsometryBlowup/lean) ([lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-MetricIsometryBlowup/lean_package.tar.gz)) | [arXiv](https://arxiv.org/abs/2009.08266) |
