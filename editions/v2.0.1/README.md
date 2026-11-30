# Exact Two-Use Saturation and Strict Three-Use Separation for the Tetrahedral Schur Channel

**Edition v2.0.1.** This typesetting patch aligns the first-page AI disclosure notice with the abstract. It keeps the research and replay instructions from v2.0.0. Historical links in the guide identify their original editions.

[GitHub release](https://github.com/eprnn/tetrahedral-schur-channel/releases/tag/v2.0.1) · [alphaXiv](https://www.alphaxiv.org/abs/2611.tetrahedral-schur-channelv3) · [Earlier edition](https://github.com/eprnn/tetrahedral-schur-channel/releases/tag/v2.0.0)

# Exact Two-Use Saturation and Strict Three-Use Separation for the Tetrahedral Schur Channel

Erno Pirinen is the responsible human author. The first public preprint appeared on 27 November 2026. This archive accompanies the common-style edition of the editorial revision dated 30 November 2026. It contains the revised [paper](paper.pdf), its matching [LaTeX source](paper.tex), and the unchanged Lean proof project and original finite checks from revision `e8109b38b255c24ba93e0dba50c2d8f4029b2d20`. [Original preprint](https://www.alphaxiv.org/abs/2611.tetrahedral-schur-channel) · [Pinned source](https://github.com/eprnn/tetrahedral-schur-channel/tree/e8109b38b255c24ba93e0dba50c2d8f4029b2d20)

The paper compares the tetrahedral Schur channel with finite mixtures of arbitrary joint unitary channels in the unhalved diamond norm. The exact distance stays the same from one use to two and increases strictly at three for each fixed subthreshold noise value. The exact three-use distance remains open below threshold. At zero noise the certified distance lies between 0.1679700724516 and 0.1785393722161. At and above the threshold the channel and all its tensor powers are mixed-unitary.

## Verify and rebuild

Extract to a fresh writable directory. From the package root, run the integrity and finite witness checks with Python 3.10 or newer.

```sh
sha256sum -c SHA256SUMS
python3 -B checks/independent_census.py
python3 -B checks/tetra_saturated_lines.py
python3 -B checks/check_separator.py
python3 -B checks/check_revision_math.py
```

The two original censuses each report 400 origin-normalized cubes. The moment classes have sizes 48, 48, 48, 64 and 192. The separator takes values 0 and 120 with multiplicities 256 and 144. The revision check independently reconstructs the Bell orbit and cube census as described in the paper and evaluates the printed distance-bound formulas.

Build from `paper.tex` with Tectonic 0.17.0 and the included [shared manuscript style](research-paper.sty). Use a separate output directory to keep the delivered PDF available for comparison.

```sh
mkdir -p rebuild
SOURCE_DATE_EPOCH=1796058000 tectonic --untrusted --outdir rebuild paper.tex
cmp paper.pdf rebuild/paper.pdf
```

The source rebuilt byte for byte in the verification environment. In a different TeX bundle or platform, compare `pdftotext -layout` output if the PDF containers differ.

## Replay the Lean proof

The [Lean guide](lean/README.md) covers Lean 4.24.0 and mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The archive includes 56 audited project modules and the separate audit driver, `TetrahedralAudit.lean`. Lake downloads pinned dependencies and writes build products inside the writable extraction. Use separate `MATHLIB_CACHE_DIR` values when fetching dependencies concurrently.

```sh
cd lean
sha256sum -c SHA256SUMS
lean --version
lake exe cache get
lake --wfail build
lake env lean --trust=0 -DwarningAsError=true TetrahedralAudit.lean
```

The audit reports 56 project modules and an empty list of direct project axioms. Its transitive axiom set is `Quot.sound`, `Classical.choice`, and `propext`. The paper's Appendix B maps claims to declarations.

## Contributions and rights

Erno Pirinen directed the research and its verification and is responsible for the manuscript. GPT-6.2 Astra (OpenAI Codex) developed the distance proofs and collective constructions, compared them with prior work, and integrated the Lean formalization. Claude Fable 5.2 derived the all-noise reduction to sector probabilities, formulated a saturated-face equality criterion, found numerical evidence for separation at sampled subthreshold noise values, and reviewed the proofs and operational assumptions. Mesh Neon drafted the original manuscript and scientific revisions. Claude Opus 5.5 reviewed the proof specifications and independently rebuilt selected Lean checks from source for an earlier draft. Codex prepared this exposition revision and checked the formulas and finite counts. No external human specialist has reviewed the manuscript. The [historical review record](REVIEW.md) describes checks performed for the first preprint.

Existing rights in the first-party manuscript, source and code are retained. Apache-2.0 applies to the portions of [PhaseMixtureRecovery.lean](lean/PhaseMixtureRecovery.lean) adapted from trureturing, Copyright 2026 The Omega Institute. The original modification notice, file-level attribution, pinned upstream source, and license text are included. Mathlib is a separately retrieved dependency under its own license. [Third-party notices](lean/THIRD-PARTY-NOTICES.md) · [Apache-2.0 license](lean/LICENSE-Apache-2.0.txt)
