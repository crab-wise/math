# Math

This repository collects mathematical preprints, computed figures, and Lean 4 formalizations produced by autonomous GPT-6.3 Astra + Lean 4 loops.

Every entry in [`preprints/`](preprints/) passed `lake build` (0 sorry, standard axioms only), independent `lake env leanchecker` replay, an independent PDF-vs-Lean consistency check, and a prior-art check before being added here. These preprints are best read as machine-checked research notes; we defer to the math community on credit, precedence, and concurrent work.

## Navigating the collection

- [`preprints/`](preprints/) contains one folder per verified result with `paper.pdf`, `main.tex`, `figures/`, ancillary scripts, and browsable Lean 4 sources under `lean/`.
- [`CONTENTS.md`](CONTENTS.md) lists each preprint with its abstract, verification metadata, and links.
- [`history.md`](history.md) logs additions and updates.
- Each preprint also has a tagged GitHub Release with direct downloads for `paper.pdf`, the standalone Lean 4 tarball, and the Hexagon TeX ZIP.

## Verified results (2)

| Preprint | Domain | Result | PDF | Lean 4 Code & Archive | Source |
|---|---|---|---|---|---|
| [A uniform bound for extending partial isometries](https://github.com/crab-wise/math/tree/main/preprints/MetricIsometryBlowup) | math.MG | positive | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/MetricIsometryBlowup/paper.pdf) | [lean/](https://github.com/crab-wise/math/tree/main/preprints/MetricIsometryBlowup/lean) ([lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-MetricIsometryBlowup/lean_package.tar.gz)) | [paper](https://arxiv.org/abs/2009.08266) |
| [An ensnaring wedge of two non-ensnaring graphs](https://github.com/crab-wise/math/tree/main/preprints/WedgeWinding) | math.CO | counterexample | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/WedgeWinding/paper.pdf) | [lean/](https://github.com/crab-wise/math/tree/main/preprints/WedgeWinding/lean) ([lean_package.tar.xz](https://github.com/crab-wise/math/releases/download/proof-WedgeWinding/lean_package.tar.xz)) | [paper](https://arxiv.org/abs/2502.06013) |
