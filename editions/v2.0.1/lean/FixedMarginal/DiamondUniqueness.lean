import FixedMarginal.DiamondTheorem
import FixedMarginal.HelstromEquality
import FixedMarginal.UniqueWeights
import FixedMarginal.UniquePhases
import FixedMarginal.PolydiscEquality

/-! Equality conditions for the one-use diamond benchmark. -/

open Matrix
open scoped BigOperators Matrix ComplexOrder Kronecker

namespace FixedMarginal

open TraceDual

noncomputable def radialChoiDifference {ι : Type*} [Fintype ι] (t : ℝ)
    (C : RadialCompetitor ι) : Matrix ChoiIndex ChoiIndex ℂ :=
  schurChoi (radialSymbol t) -
    ∑ j, (C.weight j : ℂ) • unitaryChoi (C.unitary j)

private theorem radial_symbol_diag (t : ℝ) (i : Fin 4) : radialSymbol t i i = 1 := by
  simp [radialSymbol, tetraH_diag]

private theorem radial_symbol_dephasing (t : ℝ) :
    radialSymbol t = ((1 - ((1 - t : ℝ) : ℂ)) • tetraGram) + ((1 - t : ℝ) : ℂ) • 1 := by
  ext i j
  simp [radialSymbol, tetraGram, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Attaining the Choi lower bound forces every positive-weight branch to
saturate the same witness, and forces the Choi difference to commute with its
lifted projector. No condition is imposed on zero-weight branches. -/
theorem radial_choi_equality_conditions {ι : Type*} [Fintype ι] (t : ℝ)
    (ht : Real.sqrt 3 / 2 ≤ t) (C : RadialCompetitor ι)
    (hbound : nuclearNorm (radialChoiDifference t C) ≤ radialGap t) :
    (∀ j, 0 < C.weight j →
      ((choiLift tetraP * unitaryChoi (C.unitary j)).trace).re = (2 + Real.sqrt 3) / 4) ∧
      choiLift tetraP * radialChoiDifference t C =
        radialChoiDifference t C * choiLift tetraP := by
  let X := radialChoiDifference t C
  let P := choiLift tetraP
  let c := (2 + Real.sqrt 3) / 4
  let u := fun j => ((P * unitaryChoi (C.unitary j)).trace).re
  have hX : X.IsHermitian := by
    apply Matrix.IsHermitian.sub
    · change (schurChoi (radialSymbol t))ᴴ = schurChoi (radialSymbol t)
      simp [schurChoi, choiLift_adjoint, radialSymbol, Matrix.conjTranspose_smul,
        tetraH_herm]
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.conjTranspose_smul, (unitaryChoi_positive _).isHermitian.eq]
      simp
  have hP : Pᴴ = P := by simp [P, choiLift_adjoint, tetraP_herm]
  have hPP : P * P = P := by simp [P, choiLift_mul, tetraP_sq]
  have htrace : X.trace = 0 := by
    simp [X, radialChoiDifference, Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul,
      schurChoi_trace _ (radial_symbol_diag t), unitaryChoi_trace _ (C.unitary_right _),
      ← Complex.ofReal_sum, C.total]
  have htarget : ((P * schurChoi (radialSymbol t)).trace).re = (1 + t) / 2 := by
    change ((choiLift tetraP * schurChoi (radialSymbol t)).trace).re = _
    rw [radial_symbol_dephasing, tetraSchurChoi_witness]
    ring
  have hlinear : outcomeGap P X = (1 + t) / 2 - ∑ j, C.weight j * u j := by
    unfold outcomeGap
    simp only [X, radialChoiDifference, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul, Complex.sub_re, Complex.re_sum,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, u]
    rw [htarget]
  have hu (j) : u j ≤ c := tetra_unitary_witness_bound _ (C.unitary_right j)
  have hs : ∑ j, C.weight j * c = c := by rw [← Finset.sum_mul, C.total, one_mul]
  have hdeficit : (∑ j, C.weight j * (c - u j)) ≥ 0 :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (C.nonnegative j) (sub_nonneg.mpr (hu j)))
  have hdeficit' : (∑ j, C.weight j * (c - u j)) = c - ∑ j, C.weight j * u j := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hs]
  have hdual := traceNuclear_binary_witness P X hP hPP htrace
  change 2 * outcomeGap P X ≤ nuclearNorm X at hdual
  rw [radialGap, max_eq_right (sub_nonneg.mpr ht)] at hbound
  change nuclearNorm X ≤ t - Real.sqrt 3 / 2 at hbound
  have hsaturate : (∑ j, C.weight j * (c - u j)) = 0 := by
    rw [hlinear] at hdual
    rw [hdeficit'] at hdeficit ⊢
    dsimp [c] at *
    linarith only [hdeficit, hdual, hbound]
  have hdual_eq : nuclearNorm X = 2 * outcomeGap P X := by
    rw [hlinear] at hdual ⊢
    rw [hdeficit'] at hsaturate
    dsimp [c] at *
    linarith only [hdual, hbound, hsaturate]
  refine ⟨?_, ?_⟩
  · intro j hj
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (C.nonnegative j) (sub_nonneg.mpr (hu j)))).mp
      hsaturate j (Finset.mem_univ j)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hj.ne')).symm
  · apply projector_commutes_of_nuclearNorm_eq hX hP hPP
    have hgap : outcomeGap ((2 : ℂ) • P - 1) X = 2 * outcomeGap P X := by
      simp [outcomeGap, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_smul, Complex.mul_re, htrace]
    exact hdual_eq.trans hgap.symm

private theorem compress_choiLift_commutation (P M : FourLevels)
    (h : choiLift P * choiLift M = choiLift M * choiLift P) : P * M = M * P := by
  have hinj (A B : FourLevels) (heq : choiLift A = choiLift B) : A = B := by
    let J := correlatedEmbedding
    have hcompress (X : FourLevels) : Jᴴ * choiLift X * J = X := by
      calc
        _ = (Jᴴ * J) * X * (Jᴴ * J) := by simp only [choiLift, J, Matrix.mul_assoc]
        _ = _ := by simp [J, correlatedEmbedding_isometry]
    have hh := congrArg (fun X => Jᴴ * X * J) heq
    change Jᴴ * choiLift A * J = Jᴴ * choiLift B * J at hh
    rwa [hcompress, hcompress] at hh
  apply hinj
  simpa only [choiLift_mul] using h

private theorem unitary_choi_diag (z : Fin 4 → ℂ) :
    unitaryChoi (diagonal z) = schurChoi (phaseOuter z) := by
  ext x y
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  by_cases hab : a = b <;> by_cases hcd : c = d <;>
    simp [unitaryChoi, unitaryChoiVector, schurChoi, choiLift_apply, phaseOuter,
      vecMulVec_apply, hab, hcd, star_div₀]
  ring

private theorem choiLift_sub' (A B : FourLevels) :
    choiLift (A - B) = choiLift A - choiLift B := by
  simp [choiLift, Matrix.mul_sub, Matrix.sub_mul]

private theorem choiLift_smul' (c : ℂ) (A : FourLevels) :
    choiLift (c • A) = c • choiLift A := by
  simp [choiLift, Matrix.mul_smul, Matrix.smul_mul]

private theorem choiLift_sum' {ι : Type*} [Fintype ι] (A : ι → FourLevels) :
    choiLift (∑ j, A j) = ∑ j, choiLift (A j) := by
  simp [choiLift, Matrix.mul_sum, Matrix.sum_mul]

private theorem phaseOuter_global (z : Fin 4 → ℂ) (c : ℂ) (h : ‖c‖ = 1) :
    phaseOuter (fun i => c * z i) = phaseOuter z := by
  have hc : c * star c = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  ext i j
  change (c * z i) * star (c * z j) = z i * star (z j)
  rw [star_mul']
  calc
    _ = (c * star c) * (z i * star (z j)) := by ring
    _ = _ := by rw [hc, one_mul]

private theorem diagonal_phase_action
    {m : Type*} [Fintype m] [DecidableEq m] (z : Fin 4 → ℂ)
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

/-- Positive-weight branches with phase-column representatives may include
duplicates or arbitrary global phases. Grouping such branches preserves the
response and commutation pins each group to total weight one quarter. -/
theorem radial_choi_grouped_weights {ι : Type*} [Fintype ι] (t : ℝ)
    (C : RadialCompetitor ι) (k : ι → Fin 4)
    (hbranches : ∀ j, 0 < C.weight j → ∃ c : ℂ, ‖c‖ = 1 ∧
      C.unitary j = diagonal (fun i => c * phaseMatrix tetraH i (k j)))
    (hcomm : choiLift tetraP * radialChoiDifference t C =
      radialChoiDifference t C * choiLift tetraP) :
    (∀ i : Fin 4, (∑ j, if k j = i then C.weight j else 0) = 1 / 4) ∧
    (∑ j, (C.weight j : ℂ) • unitaryChoi (C.unitary j)) =
      schurChoi (radialSymbol (Real.sqrt 3 / 2)) ∧
    (∀ (m : Type) [Fintype m] [DecidableEq m]
      (X : Matrix (Fin 4 × m) (Fin 4 × m) ℂ),
      radialMixAction C X = schurWithAncilla (radialSymbol (Real.sqrt 3 / 2)) X) := by
  let B := phaseMatrix tetraH
  let w := fun i : Fin 4 => ∑ j, if k j = i then C.weight j else 0
  let M := B * diagonal (fun i => (w i : ℂ)) * Bᴴ
  have hw : ∑ i, w i = 1 := by
    dsimp only [w]
    rw [Finset.sum_comm]
    simp [C.total]
  have hterm (j : ι) : (C.weight j : ℂ) • unitaryChoi (C.unitary j) =
      (C.weight j : ℂ) • schurChoi (phaseOuter (fun i => B i (k j))) := by
    by_cases hj : 0 < C.weight j
    · obtain ⟨c, hc, hU⟩ := hbranches j hj
      rw [hU, unitary_choi_diag, phaseOuter_global _ _ hc]
    · have hzero : C.weight j = 0 := le_antisymm (le_of_not_gt hj) (C.nonnegative j)
      simp [hzero]
  have hmatrix : (∑ j, (C.weight j : ℂ) • phaseOuter (fun i => B i (k j))) = M := by
    ext a b
    change _ = ((B * diagonal (fun i => (w i : ℂ))) * Bᴴ) a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, phaseOuter, w, Complex.ofReal_sum, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (k j)]
    · simp
      ring
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  have hmix : (∑ j, (C.weight j : ℂ) • unitaryChoi (C.unitary j)) =
      choiLift ((1 / 4 : ℂ) • M) := by
    simp_rw [hterm, schurChoi, ← choiLift_smul']
    rw [← choiLift_sum', ← hmatrix, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_comm (C.weight j : ℂ) (1 / 4 : ℂ)]
  have hcomm' : tetraP * ((1 / 4 : ℂ) • (radialSymbol t - M)) =
      ((1 / 4 : ℂ) • (radialSymbol t - M)) * tetraP := by
    apply compress_choiLift_commutation
    have hh : radialChoiDifference t C =
        choiLift ((1 / 4 : ℂ) • (radialSymbol t - M)) := by
      rw [radialChoiDifference, hmix, schurChoi, smul_sub, choiLift_sub']
    rwa [hh] at hcomm
  have hradial : tetraP * radialSymbol t = radialSymbol t * tetraP := by
    simp only [tetraP, tetraGram, radialSymbol, Matrix.smul_mul, Matrix.mul_smul, add_mul,
      mul_add, one_mul, mul_one, tetraH_sq]
    module
  have hM : tetraP * M = M * tetraP := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul] at hcomm'
    have hh := congrArg (fun X : FourLevels => (4 : ℂ) • X) hcomm'
    simp only [smul_smul] at hh
    norm_num at hh
    simp only [hradial, sub_right_inj] at hh
    exact hh
  have huniform := tetraPhase_real_weights_uniform w hw hM
  have hMend : M = radialSymbol (Real.sqrt 3 / 2) := by
    have hD : diagonal (fun i => (w i : ℂ)) = (1 / 4 : ℂ) • (1 : FourLevels) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, huniform]
    calc
      M = (1 / 4 : ℂ) • (B * Bᴴ) := by simp [M, hD]
      _ = _ := by
        rw [phaseMatrix_average_gram tetraH tetraH_herm tetraH_sq, radialSymbol]
        simp [rootThree]
  refine ⟨huniform, ?_, ?_⟩
  · rw [hmix, schurChoi, hMend]
  · intro m _ _ X
    unfold radialMixAction
    have htermAction (j : ι) :
        (C.weight j : ℂ) •
          ((C.unitary j ⊗ₖ (1 : Matrix m m ℂ)) * X *
            (C.unitary j ⊗ₖ (1 : Matrix m m ℂ))ᴴ) =
        (C.weight j : ℂ) • schurWithAncilla (phaseOuter (fun i => B i (k j))) X := by
      by_cases hj : 0 < C.weight j
      · obtain ⟨c, hc, hU⟩ := hbranches j hj
        rw [hU, diagonal_phase_action, phaseOuter_global _ _ hc]
      · have hzero : C.weight j = 0 := le_antisymm (le_of_not_gt hj) (C.nonnegative j)
        simp [hzero]
    simp_rw [htermAction]
    rw [← hMend, ← hmatrix]
    ext a b
    simp only [schurWithAncilla, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      ← mul_assoc, ← Finset.sum_mul]

private theorem radial_maximizing_branch (U : FourLevels)
    (hU : U * Uᴴ = 1)
    (heq : ((choiLift tetraP * unitaryChoi U).trace).re = (2 + Real.sqrt 3) / 4) :
    ∃ (k : Fin 4) (c : ℂ), ‖c‖ = 1 ∧
      U = diagonal (fun i => c * phaseMatrix tetraH i k) := by
  let d := fun i => U i i
  have hquad : (star d ⬝ᵥ tetraP *ᵥ d).re = 2 + Real.sqrt 3 := by
    rw [unitaryChoi_witness] at heq
    dsimp [d] at *
    linarith only [heq]
  obtain ⟨hflat, hoff⟩ := tetraP_unitary_diagonal_eq U hU hquad
  have hgram := gram_quadratic_eq tetraWᴴ d
  rw [Matrix.conjTranspose_conjTranspose, tetraW_gram] at hgram
  have hnorm : (∑ k, Complex.normSq ((tetraWᴴ *ᵥ d) k)) = 2 + Real.sqrt 3 :=
    by simpa only [Complex.normSq_eq_norm_sq] using hgram.symm.trans hquad
  obtain ⟨k, c, hc, hentries⟩ := (tetraW_phase_maximizer_iff d hflat).mp hnorm
  refine ⟨k, c, hc, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    simpa [tetraP_flatten_eq_phaseMatrix] using hentries i
  · simp [hij, hoff i j hij]

private theorem radial_chord_at_entangled {ι : Type*} [Fintype ι]
    (t : ℝ) (C : RadialCompetitor ι) :
    let X := vecMulVec entangledInput (star entangledInput)
    schurWithAncilla (radialSymbol t) X - radialMixAction C X = radialChoiDifference t C := by
  dsimp only
  have hS : schurWithAncilla (radialSymbol t) (vecMulVec entangledInput (star entangledInput)) =
      schurChoi (radialSymbol t) := by
    ext i j
    exact (schurChoi_from_entangled _ i j).symm
  rw [hS, radialMixAction, radialChoiDifference]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let V : Matrix ChoiIndex ChoiIndex ℂ := C.unitary j ⊗ₖ (1 : FourLevels)
  have hV : V *ᵥ entangledInput = unitaryChoiVector (C.unitary j) := by
    have hLift : V = (fun x y : ChoiIndex => C.unitary j x.1 y.1 *
        (if x.2 = y.2 then 1 else 0)) := by
      ext x y
      rcases x with ⟨a, b⟩
      rcases y with ⟨c, d⟩
      simp [V, Matrix.one_apply]
    rw [hLift]
    exact unitaryChoiVector_from_entangled _
  change (C.weight j : ℂ) • (V * vecMulVec entangledInput (star entangledInput) * Vᴴ) = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, hV, unitaryChoi]

/-- Any finite mixed-unitary competitor attaining the one-use diamond minimum
has the endpoint Choi matrix. Positive components are the four phase columns
up to global phase, with total mass one quarter per column. -/
theorem radial_diamond_nearest_unique {ι : Type*} [Fintype ι]
    (t : ℝ) (ht : Real.sqrt 3 / 2 ≤ t) (C : RadialCompetitor ι)
    (hbound : ∀ (k : ℕ) (X : Matrix (Fin 4 × Fin k) (Fin 4 × Fin k) ℂ),
      nuclearNorm X ≤ 1 →
      nuclearNorm (schurWithAncilla (radialSymbol t) X - radialMixAction C X) ≤ radialGap t) :
    ∃ k : ι → Fin 4,
      (∀ j, 0 < C.weight j → ∃ c : ℂ, ‖c‖ = 1 ∧
        C.unitary j = diagonal (fun i => c * phaseMatrix tetraH i (k j))) ∧
      (∀ i : Fin 4, (∑ j, if k j = i then C.weight j else 0) = 1 / 4) ∧
      (∑ j, (C.weight j : ℂ) • unitaryChoi (C.unitary j)) =
        schurChoi (radialSymbol (Real.sqrt 3 / 2)) ∧
      (∀ (m : Type) [Fintype m] [DecidableEq m]
        (X : Matrix (Fin 4 × m) (Fin 4 × m) ℂ),
        radialMixAction C X = schurWithAncilla (radialSymbol (Real.sqrt 3 / 2)) X) := by
  classical
  have hC := hbound 4 _ entangledInput_density_traceNuclear_eq_one.le
  rw [radial_chord_at_entangled] at hC
  obtain ⟨hsaturation, hcomm⟩ := radial_choi_equality_conditions t ht C hC
  have hcomponents (j : ι) (hj : 0 < C.weight j) :=
    radial_maximizing_branch (C.unitary j) (C.unitary_right j) (hsaturation j hj)
  let k : ι → Fin 4 := fun j => if hj : 0 < C.weight j then Classical.choose (hcomponents j hj) else 0
  have hbranches (j : ι) (hj : 0 < C.weight j) : ∃ c : ℂ, ‖c‖ = 1 ∧
      C.unitary j = diagonal (fun i => c * phaseMatrix tetraH i (k j)) := by
    simpa [k, hj] using Classical.choose_spec (hcomponents j hj)
  exact ⟨k, hbranches, radial_choi_grouped_weights t C k hbranches hcomm⟩

end FixedMarginal
