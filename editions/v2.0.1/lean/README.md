# Tetrahedral dephasing in Lean

The proof package uses the unhalved diamond norm. Its competitors are finite
probability mixtures of arbitrary joint unitary channels on the declared
carriers. The diamond variational problem allows every finite ancilla
dimension and arbitrary complex inputs in the trace-norm unit ball.

## Build and audit

The toolchain is Lean 4.24.0. Lake pins mathlib at
f897ebcf72cd16f89ab4577d0c826cd14afaafc7 and locks its transitive dependencies
in lake-manifest.json. Run the following in a writable copy of the source
directory. Lake keeps dependencies and build products in that copy's .lake
directory.

~~~sh
sha256sum -c SHA256SUMS
lean --version
lake exe cache get
lake --wfail build
lake env lean --trust=0 -DwarningAsError=true TetrahedralAudit.lean
~~~

The package checks every source with --trust=0 and -DwarningAsError=true.
The finite saturated-cube check can take several minutes. TetrahedralAudit
imports the published proof roots and audits all 56 project modules in
their transitive closure. The allowed axioms are propext, Classical.choice,
and Quot.sound.

## Published proof roots

- [NamedComparison](NamedComparison.lean) proves that at each subthreshold
  dephasing fraction the unrestricted three-use optimum strictly exceeds
  the exact two-use optimum at the same fraction.
- [PaddedDiamond](PaddedDiamond.lean) proves a common strict margin for
  every finite number of extra uses at each fixed subthreshold fraction.
- [ThresholdTensor](ThresholdTensor.lean) constructs an exact tensor
  mixed-unitary action at and above threshold.
- [CollectiveNearest](two-use-equality/CollectiveNearest.lean) proves
  attainment and uniqueness of the nearest two-use channel action at
  zero noise.
- [AllNoiseBounds](AllNoiseBounds.lean) gives explicit quantitative
  three-use lower witnesses.
- [ThirdUseBracket](FixedMarginal/ThirdUseBracket.lean),
  [ThirdUseUpper](FixedMarginal/ThirdUseUpper.lean), and
  [ThirdUseRationalUpper](FixedMarginal/ThirdUseRationalUpper.lean)
  check the noiseless three-use bounds and constructive contenders.
- [DiamondUniqueness](FixedMarginal/DiamondUniqueness.lean) proves the
  closest-channel uniqueness result for one use below threshold.

See [third-party notices](THIRD-PARTY-NOTICES.md) for source attribution.
