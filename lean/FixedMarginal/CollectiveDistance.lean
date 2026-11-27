import FixedMarginal.CollectiveLower
import FixedMarginal.CollectiveUpper

/-! Exact unhalved distance for two uses of the tetrahedral Schur channel. -/
namespace FixedMarginal

open Matrix TraceDual
open scoped Matrix Kronecker BigOperators ComplexOrder

/-- The joint competitor may apply any sixteen-level unitary on its two input
carriers. Its classical mixture weights are independent of the input. -/
structure CollectiveUnitaryMixture (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  unitary : ι → Matrix TwoUseSystem TwoUseSystem ℂ
  nonnegative : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1
  unitary_right : ∀ i, unitary i * (unitary i)ᴴ = 1

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The joint mixed-unitary channel amplified by the identity on an arbitrary finite ancilla. -/
noncomputable def CollectiveUnitaryMixture.action {ι : Type*} [Fintype ι]
    (C : CollectiveUnitaryMixture ι) (X : Matrix (TwoUseSystem × m) (TwoUseSystem × m) ℂ) :
    Matrix (TwoUseSystem × m) (TwoUseSystem × m) ℂ :=
  ∑ i, (C.weight i : ℂ) •
    ((C.unitary i ⊗ₖ (1 : Matrix m m ℂ)) * X * (C.unitary i ⊗ₖ (1 : Matrix m m ℂ))ᴴ)

/-- The product of two copies of the same Schur channel, where noise 1 is full dephasing. -/
noncomputable def collectiveTarget (noise : ℝ) : Matrix TwoUseSystem TwoUseSystem ℂ :=
  radialSymbol (1 - noise) ⊗ₖ radialSymbol (1 - noise)

/-- The unhalved distance. -/
noncomputable def collectiveGap (noise : ℝ) : ℝ :=
  max 0 (1 - Real.sqrt 3 / 2 - noise)

private theorem collectiveRadialGap (noise : ℝ) :
    radialGap (1 - noise) = collectiveGap noise := by
  unfold radialGap collectiveGap
  rw [sub_right_comm]

private theorem baseSymbol_eq_radial (noise : ℝ) :
    CollectiveUpper.baseSymbol (1 - noise / 2) = radialSymbol (1 - noise) := by
  rw [CollectiveUpper.baseSymbol_dephasing]
  ext i j
  simp [radialSymbol, tetraGram, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_sub]
  ring

/-- The compressed Choi matrix of the sixteen-level Bell mixture has trace one. -/
theorem collectiveBell_normalized_trace :
    (((1 / 16 : ℂ) • CollectiveUpper.bellMixture.symbol)).trace = 1 := by
  let C := CollectiveUpper.bellMixture
  have hunit (i : Fin 12) (x : TwoUseSystem) :
      C.phase i x * star (C.phase i x) = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, C.unit]
  have hdiag (x : TwoUseSystem) : C.symbol x x = 1 := by
    change (∑ i, (C.weight i : ℂ) * (C.phase i x * star (C.phase i x))) = 1
    simp_rw [hunit, mul_one]
    rw [← Complex.ofReal_sum, C.total, Complex.ofReal_one]
  change (((1 / 16 : ℂ) • C.symbol)).trace = 1
  norm_num [Matrix.trace, Matrix.smul_apply, hdiag]

/-- The PP mass of the Bell orbit uses the normalized Choi factor 1/16. -/
theorem collectiveBell_pp_mass :
    ((tetraP ⊗ₖ tetraP) *
      ((1 / 16 : ℂ) • CollectiveUpper.bellMixture.symbol)).trace.re =
      (2 + Real.sqrt 3) / 4 := by
  have hz : tetraP * (1 - tetraP) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, tetraP_sq, sub_self]
  have hPP : (tetraP ⊗ₖ tetraP) * (tetraP ⊗ₖ tetraP) = tetraP ⊗ₖ tetraP := by
    rw [← Matrix.mul_kronecker_mul, tetraP_sq]
  have hQQ : (tetraP ⊗ₖ tetraP) * ((1 - tetraP) ⊗ₖ (1 - tetraP)) = 0 := by
    rw [← Matrix.mul_kronecker_mul, hz, Matrix.zero_kronecker]
  have htr : (tetraP ⊗ₖ tetraP).trace = 4 := by
    rw [Matrix.trace_kronecker, tetraP_trace]
    norm_num
  rw [CollectiveUpper.bellMixture_symbol]
  simp [CollectiveUpper.sectorSymbol, CollectiveWeights.bellWeights,
    Matrix.mul_add, Matrix.trace_smul, hPP, hQQ, htr, CollectiveUpper.q, Complex.real_smul]
  ring

/-- A phase-mixture certificate is a particular instance of the unrestricted competitor. -/
noncomputable def collectiveMixtureOfPhases {ι : Type*} [Fintype ι]
    (C : CollectiveUpper.PhaseMixture TwoUseSystem ι) : CollectiveUnitaryMixture ι :=
  ⟨C.weight, fun i => diagonal (C.phase i), C.nonnegative, C.total, C.diagonal_unitary⟩

theorem collectiveMixtureOfPhases_action {ι : Type*} [Fintype ι]
    (C : CollectiveUpper.PhaseMixture TwoUseSystem ι)
    (X : Matrix (TwoUseSystem × m) (TwoUseSystem × m) ℂ) :
    (collectiveMixtureOfPhases C).action X = schurWithAncilla C.symbol X :=
  (C.action X).symm

/-- The same normalized fixed-spectator input supplies the lower bound for every
finite mixture of arbitrary joint unitaries. -/
theorem collective_distance_lower {ι : Type*} [Fintype ι] (noise : ℝ) (s : Fin 4)
    (C : CollectiveUnitaryMixture ι) :
    nuclearNorm (spectatorInputDensity s) = 1 ∧
    collectiveGap noise ≤ nuclearNorm
      (schurWithAncilla (collectiveTarget noise) (spectatorInputDensity s) -
        C.action (spectatorInputDensity s)) := by
  simpa only [collectiveTarget, CollectiveUnitaryMixture.action, twoUseUnitaryAction,
    spectatorProductOutput, collectiveRadialGap] using
    tetra_two_use_diamond_lower (1 - noise) s C.weight C.unitary C.nonnegative C.total C.unitary_right

/-- The certified finite phase mixture attains the upper bound over arbitrary
ancilla dimensions and arbitrary complex inputs in the nuclear unit ball. -/
theorem collective_distance_upper (noise : ℝ) (h0 : 0 ≤ noise) (h1 : noise ≤ 1) :
    ∃ (ι : Type) (inst : Fintype ι), letI := inst
      ∃ C : CollectiveUnitaryMixture ι, ∀ (k : ℕ)
        (X : Matrix (TwoUseSystem × Fin k) (TwoUseSystem × Fin k) ℂ), nuclearNorm X ≤ 1 →
        nuclearNorm (schurWithAncilla (collectiveTarget noise) X - C.action X) ≤
          collectiveGap noise := by
  obtain ⟨ι, inst, C, hC⟩ := CollectiveUpper.physical_upper noise h0 h1
  letI := inst
  refine ⟨ι, inst, collectiveMixtureOfPhases C, ?_⟩
  intro k X hX
  simpa only [collectiveGap, collectiveTarget, collectiveMixtureOfPhases_action,
    baseSymbol_eq_radial] using hC (Fin k) X hX

/-- Uniform finite-ancilla error bounds achievable by some joint mixed-unitary channel. -/
def achievableCollectiveErrors (noise : ℝ) : Set ℝ :=
  {e | ∃ (ι : Type) (inst : Fintype ι), letI := inst
    ∃ C : CollectiveUnitaryMixture ι, ∀ (k : ℕ)
      (X : Matrix (TwoUseSystem × Fin k) (TwoUseSystem × Fin k) ℂ), nuclearNorm X ≤ 1 →
      nuclearNorm (schurWithAncilla (collectiveTarget noise) X - C.action X) ≤ e}

/-- The exact minimum is the least achievable uniform upper bound in the
unhalved finite-ancilla diamond variational problem. -/
theorem collective_distance_isLeast (noise : ℝ) (h0 : 0 ≤ noise) (h1 : noise ≤ 1) :
    IsLeast (achievableCollectiveErrors noise) (collectiveGap noise) := by
  constructor
  · exact collective_distance_upper noise h0 h1
  · rintro e ⟨ι, inst, C, hC⟩
    letI := inst
    obtain ⟨hX, hlo⟩ := collective_distance_lower noise 0 C
    exact hlo.trans (hC 4 _ hX.le)

/-- The optimum equals the already-established single-use distance for the matching radial parameter. -/
theorem collective_distance_eq_single_use (noise : ℝ) (h0 : 0 ≤ noise) (h1 : noise ≤ 1) :
    IsLeast (achievableCollectiveErrors noise) (radialGap (1 - noise)) := by
  rw [collectiveRadialGap]
  exact collective_distance_isLeast noise h0 h1

end FixedMarginal
