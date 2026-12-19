# Math

Just slopping it up in Lean 4 with Astra 6.3. This repo holds the math problems the robot managed to prove or break, along with the Lean files, computed figures, and short PDF writeups.

Before anything lands in [`preprints/`](preprints/), it has to compile cleanly with `lake build` (0 `sorry`, standard axioms only), pass an independent `lake env leanchecker` run, match the PDF statement and figures against the Lean code, and clear a quick prior-art search. The writeups are surely a bit rough on my part, and the Lean files are the source of truth. If someone already solved one of these or got there first, all credit goes to them.

## What's in here

- [`preprints/`](preprints/) has one folder per problem: `paper.pdf`, `main.tex`, `figures/`, helper scripts, and the browsable Lean files under `lean/`.
- [`CONTENTS.md`](CONTENTS.md) lists each problem with its short summary, check stats, and links.
- [`history.md`](history.md) tracks what was added and when.
- Each problem also has a GitHub Release with direct downloads for `paper.pdf`, a standalone Lean tarball (`./verify.sh`), and the TeX source zip.

## Results (2)

| Problem | Area | Result | PDF | Lean code & tarball | Original paper |
|---|---|---|---|---|---|
| [A uniform bound for extending partial isometries](https://github.com/crab-wise/math/tree/main/preprints/MetricIsometryBlowup) | math.MG | proof | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/MetricIsometryBlowup/paper.pdf) | [lean/](https://github.com/crab-wise/math/tree/main/preprints/MetricIsometryBlowup/lean) ([lean_package.tar.gz](https://github.com/crab-wise/math/releases/download/proof-MetricIsometryBlowup/lean_package.tar.gz)) | [arXiv](https://arxiv.org/abs/2009.08266) |
| [An ensnaring wedge of two non-ensnaring graphs](https://github.com/crab-wise/math/tree/main/preprints/WedgeWinding) | math.CO | counterexample | [paper.pdf](https://github.com/crab-wise/math/blob/main/preprints/WedgeWinding/paper.pdf) | [lean/](https://github.com/crab-wise/math/tree/main/preprints/WedgeWinding/lean) ([lean_package.tar.xz](https://github.com/crab-wise/math/releases/download/proof-WedgeWinding/lean_package.tar.xz)) | [arXiv](https://arxiv.org/abs/2502.06013) |
