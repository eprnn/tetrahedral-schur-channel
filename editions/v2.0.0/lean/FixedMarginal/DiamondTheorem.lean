import FixedMarginal.CompleteSchur
import FixedMarginal.PublishedWitness
import FixedMarginal.TraceWitness
import FixedMarginal.Threshold

/-! Exact unhalved finite-ancilla diamond variational bounds on the tetrahedral ray. -/
namespace FixedMarginal

open Matrix TraceDual
open scoped BigOperators Matrix ComplexOrder Kronecker

abbrev FourLevels := Matrix (Fin 4) (Fin 4) ℂ

/-- The explicit tetrahedral coordinates are those of tetraH in Tetrahedron. -/
noncomputable def radialSymbol (t : ℝ) : FourLevels :=
  1 + (t : ℂ) • tetraH

noncomputable def radialGap (t : ℝ) : ℝ := max 0 (t - Real.sqrt 3 / 2)

/-- A finite mixture of arbitrary four-level unitaries, with classical weights. -/
structure RadialCompetitor (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  unitary : ι → FourLevels
  nonnegative : ∀ j, 0 ≤ weight j
  total : ∑ j, weight j = 1
  unitary_right : ∀ j, unitary j * (unitary j)ᴴ = 1

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The competitor acts on the system and acts trivially on the ancilla. -/
noncomputable def radialMixAction {ι : Type*} [Fintype ι] (C : RadialCompetitor ι)
    (X : Matrix (Fin 4 × m) (Fin 4 × m) ℂ) :
    Matrix (Fin 4 × m) (Fin 4 × m) ℂ :=
  ∑ j, (C.weight j : ℂ) •
    ((C.unitary j ⊗ₖ (1 : Matrix m m ℂ)) * X * (C.unitary j ⊗ₖ (1 : Matrix m m ℂ))ᴴ)

private theorem radialSymbol_eq_dephasing (t : ℝ) :
    radialSymbol t = ((1 - ((1 - t : ℝ) : ℂ)) • tetraGram) + ((1 - t : ℝ) : ℂ) • 1 := by
  ext i j
  simp [radialSymbol, tetraGram, Complex.ofReal_sub, Complex.ofReal_one]
  ring

private theorem radialSymbol_diag (t : ℝ) (i : Fin 4) : radialSymbol t i i = 1 := by
  simp [radialSymbol, tetraH_diag]

private theorem unitary_action_at_choi (U : FourLevels) :
    (U ⊗ₖ (1 : FourLevels)) * vecMulVec entangledInput (star entangledInput) *
      (U ⊗ₖ (1 : FourLevels))ᴴ = unitaryChoi U := by
  let V : Matrix ChoiIndex ChoiIndex ℂ := U ⊗ₖ (1 : FourLevels)
  have hV : V *ᵥ entangledInput = unitaryChoiVector U := by
    have hLift : V = (fun x y : ChoiIndex => U x.1 y.1 *
        (if x.2 = y.2 then 1 else 0)) := by
      ext x y
      rcases x with ⟨a, b⟩
      rcases y with ⟨c, d⟩
      simp [V, Matrix.one_apply]
    rw [hLift]
    exact unitaryChoiVector_from_entangled U
  change V * vecMulVec entangledInput (star entangledInput) * Vᴴ = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, hV, unitaryChoi]

/-- For every finite unitary mixture, the single normalized Choi input is a
lower witness in the unhalved diamond variational problem. -/
theorem radial_diamond_lower {ι : Type*} [Fintype ι] (t : ℝ)
    (C : RadialCompetitor ι) :
    let X := vecMulVec entangledInput (star entangledInput)
    nuclearNorm X = 1 ∧
    radialGap t ≤ nuclearNorm (schurWithAncilla (radialSymbol t) X - radialMixAction C X) := by
  dsimp only
  refine ⟨entangledInput_density_traceNuclear_eq_one, ?_⟩
  have hSchur : schurWithAncilla (radialSymbol t) (vecMulVec entangledInput (star entangledInput)) =
      schurChoi (radialSymbol t) := by
    ext i j
    exact (schurChoi_from_entangled _ i j).symm
  rw [hSchur, radialMixAction]
  simp_rw [unitary_action_at_choi]
  let X := schurChoi (radialSymbol t) - ∑ j, (C.weight j : ℂ) • unitaryChoi (C.unitary j)
  let E := choiLift tetraP
  have htr : X.trace = 0 := by
    simp [X, Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul,
      schurChoi_trace _ (radialSymbol_diag t), unitaryChoi_trace _ (C.unitary_right _),
      ← Complex.ofReal_sum, C.total]
  have hnorm := traceNuclear_binary_witness E X
    (by change Eᴴ = E; simp [E, choiLift_adjoint, tetraP_herm])
    (by simp [E, choiLift_mul, tetraP_sq]) htr
  have hw := tetra_mixed_unitary_witness_gap (1 - t) C.weight C.unitary
    C.nonnegative C.total C.unitary_right
  rw [← radialSymbol_eq_dephasing] at hw
  have hlinear : (E * X).trace.re =
      (E * schurChoi (radialSymbol t)).trace.re -
        ∑ j, C.weight j * (E * unitaryChoi (C.unitary j)).trace.re := by
    simp [X, Matrix.mul_sub, Matrix.mul_sum, Matrix.trace_sub,
      Matrix.trace_sum, Matrix.trace_smul, Complex.mul_re]
  rw [hlinear] at hnorm
  change radialGap t ≤ nuclearNorm X
  exact max_le (nuclearNorm_nonneg _) (by linarith only [hw, hnorm])

private theorem tetraH_schur_nuclear_contract (X : Matrix (Fin 4 × m) (Fin 4 × m) ℂ) :
    nuclearNorm (schurWithAncilla tetraH X) ≤ nuclearNorm X := by
  let symbol : Matrix (Fin 4 × m) (Fin 4 × m) ℂ := fun i j => tetraH i.1 j.1
  change nuclearNorm (TraceDual.schur symbol X) ≤ nuclearNorm X
  apply nuclearNorm_schur_le
  intro Y hY
  have hm : tetraH.map star = tetraHᵀ := by rw [← Matrix.conjTranspose_transpose, tetraH_herm]
  have hU : (tetraH.map star)ᴴ * (tetraH.map star) = 1 := by
    rw [hm, Matrix.transpose_conjTranspose, hm, ← Matrix.transpose_mul, tetraH_sq,
      Matrix.transpose_one]
  change IsContraction (schurWithAncilla (tetraH.map star) Y)
  exact schurWithAncilla_operator_contraction (tetraH.map star) hU Y hY

private theorem phase_diagonal_unitary (z : Fin 4 → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    diagonal z * (diagonal z)ᴴ = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  · simp [h]

private theorem phase_action (z : Fin 4 → ℂ)
    (X : Matrix (Fin 4 × m) (Fin 4 × m) ℂ) :
    (diagonal z ⊗ₖ (1 : Matrix m m ℂ)) * X * (diagonal z ⊗ₖ (1 : Matrix m m ℂ))ᴴ =
      schurWithAncilla (phaseOuter z) X := by
  have h : diagonal z ⊗ₖ (1 : Matrix m m ℂ) = diagonal (fun i : Fin 4 × m => z i.1) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp
  rw [h, Matrix.diagonal_conjTranspose]
  ext i j
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, schurWithAncilla, phaseOuter]
  ring

/-- An explicit diagonal phase mixture achieves the upper bound simultaneously
for every finite ancilla and every operator of nuclear norm at most one. -/
theorem radial_diamond_attainment (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : RadialCompetitor (Fin 4 ⊕ Fin 4), ∀ (k : ℕ)
      (X : Matrix (Fin 4 × Fin k) (Fin 4 × Fin k) ℂ), nuclearNorm X ≤ 1 →
      nuclearNorm (schurWithAncilla (radialSymbol t) X - radialMixAction C X) ≤ radialGap t := by
  let endpoint := Real.sqrt 3 / 2
  let v := min t endpoint
  have hep : 0 < endpoint := div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)
  have hv : 0 ≤ v := le_min ht hep.le
  have hvl : v / endpoint ≤ 1 := (div_le_one hep).2 (min_le_right _ _)
  obtain ⟨p, z, hp, hs, hz, hsum⟩ :=
    phaseMatrix_convex_decomposition tetraH tetraH_herm tetraH_sq tetraH_diag
      tetraH_offdiag_norm (v / endpoint) (div_nonneg hv hep.le) hvl
  have hsymbol : (∑ j, (p j : ℂ) • phaseOuter (z j)) = radialSymbol v := by
    rw [hsum, radialSymbol]
    have hrs : ((v / endpoint : ℝ) : ℂ) * rootThree / 2 = (v : ℂ) := by
      have hreal : v / endpoint * Real.sqrt 3 / 2 = v := by
        rw [mul_div_assoc, show Real.sqrt 3 / 2 = endpoint from rfl, div_mul_cancel₀ _ hep.ne']
      simpa only [rootThree, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
        using congrArg (fun x : ℝ => (x : ℂ)) hreal
    rw [hrs]
  let C : RadialCompetitor (Fin 4 ⊕ Fin 4) :=
    ⟨p, fun j => diagonal (z j), hp, hs, fun j => phase_diagonal_unitary _ (hz j)⟩
  refine ⟨C, ?_⟩
  intro k X hX
  have hmix : radialMixAction C X = schurWithAncilla (radialSymbol v) X := by
    rw [← hsymbol]
    unfold radialMixAction
    dsimp only [C]
    simp_rw [phase_action]
    ext i j
    simp only [schurWithAncilla, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
  rw [hmix]
  have hdiff : schurWithAncilla (radialSymbol t) X - schurWithAncilla (radialSymbol v) X =
      (t - v) • schurWithAncilla tetraH X := by
    ext i j
    simp [schurWithAncilla, radialSymbol, Complex.real_smul, Complex.ofReal_sub]
    ring
  rw [hdiff, nuclearNorm_real_smul _ (sub_nonneg.mpr (min_le_left _ _))]
  have hgap : t - v = radialGap t := by
    unfold radialGap
    by_cases h : t ≤ endpoint
    · rw [show v = t from min_eq_left h, sub_self, max_eq_left (sub_nonpos.mpr h)]
    · rw [show v = endpoint from min_eq_right (le_of_not_ge h),
        max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
  rw [hgap]
  exact mul_le_of_le_one_right (le_max_left 0 _) ((tetraH_schur_nuclear_contract X).trans hX)

/-- On the physical ray the target symbol is positive with unit diagonal. -/
theorem radialSymbol_correlation (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    (radialSymbol t).PosSemidef ∧ ∀ i, radialSymbol t i i = 1 := by
  refine ⟨?_, radialSymbol_diag t⟩
  have h : radialSymbol t = t • tetraGram + (1 - t) • (1 : FourLevels) := by
    rw [radialSymbol_eq_dephasing]
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_sub]
  rw [h]
  exact (tetraGram_posSemidef.smul ht).add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr ht₁))

/-- The exhibited competitor's worst-case bound is itself attained at the fixed
Choi input, proving the exact unhalved minimax value together with
`radial_diamond_lower`. -/
theorem radial_diamond_exact (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : RadialCompetitor (Fin 4 ⊕ Fin 4),
      (∀ (k : ℕ) (Y : Matrix (Fin 4 × Fin k) (Fin 4 × Fin k) ℂ), nuclearNorm Y ≤ 1 →
        nuclearNorm (schurWithAncilla (radialSymbol t) Y - radialMixAction C Y) ≤ radialGap t) ∧
      (let X := vecMulVec entangledInput (star entangledInput)
       nuclearNorm X = 1 ∧
       nuclearNorm (schurWithAncilla (radialSymbol t) X - radialMixAction C X) = radialGap t) := by
  obtain ⟨C, hC⟩ := radial_diamond_attainment t ht
  obtain ⟨hX, hlo⟩ := radial_diamond_lower t C
  exact ⟨C, hC, hX, le_antisymm (hC 4 _ hX.le) hlo⟩

/-- Uniform finite-ancilla upper bounds achievable by some finite mixture. -/
def achievableRadialErrors (t : ℝ) : Set ℝ :=
  {e | ∃ (ι : Type) (inst : Fintype ι), letI := inst
    ∃ C : RadialCompetitor ι, ∀ (k : ℕ)
      (X : Matrix (Fin 4 × Fin k) (Fin 4 × Fin k) ℂ), nuclearNorm X ≤ 1 →
      nuclearNorm (schurWithAncilla (radialSymbol t) X - radialMixAction C X) ≤ e}

/-- The exact unhalved diamond minimum over finite mixed-unitary channels,
expressed as the least achievable uniform upper bound. -/
theorem radial_diamond_isLeast (t : ℝ) (ht : 0 ≤ t) :
    IsLeast (achievableRadialErrors t) (radialGap t) := by
  constructor
  · obtain ⟨C, hC⟩ := radial_diamond_attainment t ht
    exact ⟨Fin 4 ⊕ Fin 4, inferInstance, C, hC⟩
  · rintro e ⟨ι, inst, C, hC⟩
    letI := inst
    obtain ⟨hX, hlo⟩ := radial_diamond_lower t C
    exact hlo.trans (hC 4 _ hX.le)

end FixedMarginal
