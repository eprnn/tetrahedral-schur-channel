# Exact Two-Use Saturation and Strict Three-Use Separation for the Tetrahedral Schur Channel

## Revised preprint · 12 December 2026

This preprint updates the layout, AI contributions and verification statement. It has not been peer reviewed.

**Exact Two-Use Saturation and Strict Three-Use Separation for the Tetrahedral Schur Channel** · v2.0.2

[PDF](editions/v2.0.2/paper.pdf) · [Source](editions/v2.0.2/paper-source.zip) · [Changes](editions/v2.0.2/EDITION-NOTES.md) · [GitHub release](https://github.com/eprnn/tetrahedral-schur-channel/releases/tag/v2.0.2) · [Paper page](https://ernopirinen.com/research/tetrahedral-schur-channel/) · [Zenodo](https://doi.org/10.5281/zenodo.25127701)

## Research and earlier materials

<!-- manuscript-edition:start -->
**Edition v2.0.1.** The first-page AI disclosure notice now aligns with the abstract. The scientific content is unchanged.

[Previous PDF](paper.pdf) · [Editable source](editions/v2.0.1/paper.tex) · [Reproduction guide](editions/v2.0.1/README.md)

[GitHub release](https://github.com/eprnn/tetrahedral-schur-channel/releases/tag/v2.0.1) · [alphaXiv](https://www.alphaxiv.org/abs/2611.tetrahedral-schur-channelv3) · [Earlier edition](https://github.com/eprnn/tetrahedral-schur-channel/releases/tag/v2.0.0) · [Zenodo](https://doi.org/10.5281/zenodo.24695977)
<!-- manuscript-edition:end -->

**Erno Pirinen** is the responsible human author. Read the [preprint on alphaXiv](https://www.alphaxiv.org/abs/2611.tetrahedral-schur-channelv3). It contains the [paper](paper.pdf), its [LaTeX source](paper.tex), a [pinned Lean proof project](lean/README.md), and two independent implementations of the finite enumeration used in the proof. No external human specialist has reviewed this manuscript.

Consider a channel that partially erases phase information in a four-level system. How closely can a random choice of reversible operations reproduce it? Even allowing an arbitrary joint unitary on all the inputs, the best achievable error stays the same from one use to two, then increases strictly at three. This holds below the dephasing threshold of this particular channel. At and above threshold a random choice of diagonal unitaries reproduces the channel exactly at every number of uses.

The error is the unhalved diamond distance. At zero added noise the one- and two-use error is 1 − √3/2. The certified three-use error lies strictly between 0.1679700724516 and 0.1785393722161. Its exact value is unknown.

## Reproduce the result

Follow the [Lean instructions](lean/README.md) for the complete theorem. The proof covers arbitrary finite mixtures of joint unitaries, every finite reference system, and every complex input of trace norm at most one. The range of added noise is continuous.

The following smaller checks use Python 3.10 or newer and its standard library. From the repository root run

~~~sh
python3 checks/independent_census.py
python3 checks/tetra_saturated_lines.py
python3 checks/check_separator.py
~~~

The first check grows cubes one cell at a time. The second joins compatible slices. Both find 400 normalized saturated cubes. The third evaluates the separating inequality on every resulting moment class. It returns 256 cases with integer slack zero and 144 with slack 120. These checks cover the finite equality case. The reduction from arbitrary unitaries, the exclusion of the remaining equality candidates, and the compactness step are in the Lean project.

The paper derives its specific separation using one input with a 64-level reference and one measurement with eight outcomes. General nondecrease with extra Schur copies already follows from earlier results. The precise comparison with that literature, the source of the tetrahedral family, and uncertainty about the best three-use approximation are documented in the manuscript. [Yu–Duan–Xu](https://arxiv.org/abs/1201.1172) · [Exact Schur distance reduction](https://www.trureturing.org/research/yu-duan-xu-2017-schur-channel-diamond-equality/)

## Contributions and review

Erno Pirinen directed the research and its verification standards. Mesh Neon wrote the first manuscript and scientific revisions. OpenAI Codex (Astra) integrated the mathematics and Lean proofs and reviewed the manuscript against the formal statements and primary sources. Additional Codex workers rebuilt and challenged the proofs. Claude Opus 5.5 independently rebuilt the main comparison and reviewed the mathematical scope and previous literature. Claude Fable contributed earlier exploratory work on the measurement sectors. The [review record](REVIEW.md) documents what was tested and corrected.
