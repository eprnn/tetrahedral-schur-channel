import CollectiveGram
import CollectiveTwoUseEquality
import FixedMarginal.CollectiveDistance
import FixedMarginal.HelstromEquality

/-! The unique nearest collective mixed-unitary channel at zero added noise. -/

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace FixedMarginal
namespace CollectiveNearest

open TraceDual CollectiveClassification CollectiveTwoUseEquality CollectiveGram

private abbrev System := TwoUseSystem
private abbrev Joint := System × System

private noncomputable abbrev lift := @thirdUseLift System _ _
private abbrev embedding : Matrix Joint System ℂ := thirdUseEmbedding

private theorem embedding_isometry : embeddingᴴ * embedding = (1 : Matrix System System ℂ) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, thirdUseEmbedding,
    Matrix.one_apply, Prod.mk.injEq, eq_comm]

private theorem lift_apply (M : Matrix System System ℂ) (x y : Joint) :
    lift M x y = if x.1 = x.2 ∧ y.1 = y.2 then M x.1 y.1 else 0 := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  by_cases hab : a = b <;> by_cases hcd : c = d
  · subst b
    subst d
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · have hy (i : System) : ¬ (c = i ∧ d = i) := fun h => hcd (h.1.trans h.2.symm)
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, hy, hcd]
  · have hx (i : System) : ¬ (a = i ∧ b = i) := fun h => hab (h.1.trans h.2.symm)
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, hx, hab]
  · have hx (i : System) : ¬ (a = i ∧ b = i) := fun h => hab (h.1.trans h.2.symm)
    have hy (i : System) : ¬ (c = i ∧ d = i) := fun h => hcd (h.1.trans h.2.symm)
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, hx, hy, hab]

private theorem lift_mul (M N : Matrix System System ℂ) : lift M * lift N = lift (M * N) := by
  change embedding * M * embeddingᴴ * (embedding * N * embeddingᴴ) = _
  calc
    _ = embedding * (M * (embeddingᴴ * embedding) * N) * embeddingᴴ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [embedding_isometry, Matrix.mul_one]; rfl

private theorem lift_trace (M : Matrix System System ℂ) : (lift M).trace = M.trace := by
  change (embedding * M * embeddingᴴ).trace = M.trace
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, embedding_isometry, Matrix.one_mul]

private theorem lift_adjoint (M : Matrix System System ℂ) : (lift M)ᴴ = lift Mᴴ := by
  simp [thirdUseLift, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem lift_injective : Function.Injective lift := by
  intro M N h
  ext i j
  have h' := congrFun (congrFun h (i, i)) (j, j)
  simpa only [lift_apply, true_and, if_true] using h'

private theorem lift_smul (c : ℂ) (M : Matrix System System ℂ) : lift (c • M) = c • lift M := by
  simp [thirdUseLift, Matrix.mul_smul, Matrix.smul_mul]

noncomputable def twoUseInputDensity : Matrix Joint Joint ℂ :=
  vecMulVec twoUseInput (star twoUseInput)

theorem twoUseInputDensity_nuclearNorm : nuclearNorm twoUseInputDensity = 1 := by
  apply pureDensity_nuclearNorm_eq_one
  simp [dotProduct, Pi.star_apply, twoUseInput, Fintype.sum_prod_type]
  rw [map_ofNat]
  norm_num

private theorem schur_at_input (M : Matrix System System ℂ) :
    schurWithAncilla M twoUseInputDensity = lift ((1 / 16 : ℂ) • M) := by
  ext x y
  rw [lift_apply]
  by_cases hx : x.1 = x.2 <;> by_cases hy : y.1 = y.2 <;>
    simp [schurWithAncilla, twoUseInputDensity, twoUseInput, vecMulVec_apply, hx, hy]
  ring

private theorem target_symbol :
    collectiveTarget 0 = (4 : ℂ) • productProjector := by
  have hs : radialSymbol 1 = (2 : ℂ) • tetraP := by
    simpa [radialSymbol, tetraGram] using tetraGram_eq_two_smul_tetraP
  ext i j
  simp only [collectiveTarget, sub_zero, hs, productProjector, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

private theorem productProjector_herm : productProjectorᴴ = productProjector := by
  simp [productProjector, Matrix.conjTranspose_kronecker, tetraP_herm]

private theorem productProjector_sq : productProjector * productProjector = productProjector := by
  rw [productProjector, ← Matrix.mul_kronecker_mul, tetraP_sq]

private theorem witness_herm : twoUseChoiWitnessᴴ = twoUseChoiWitness := by
  simpa only [twoUseChoiWitness, lift_adjoint] using congrArg lift productProjector_herm

private theorem witness_sq : twoUseChoiWitness * twoUseChoiWitness = twoUseChoiWitness := by
  simpa only [twoUseChoiWitness, lift_mul] using congrArg lift productProjector_sq

private theorem witness_trace : twoUseChoiWitness.trace = 4 := by
  rw [twoUseChoiWitness, lift_trace, productProjector, Matrix.trace_kronecker, tetraP_trace]
  norm_num

private theorem target_at_input :
    schurWithAncilla (collectiveTarget 0) twoUseInputDensity = (1 / 4 : ℂ) • twoUseChoiWitness := by
  rw [schur_at_input, target_symbol, smul_smul]
  rw [show (1 / 16 : ℂ) * 4 = 1 / 4 by norm_num, lift_smul, twoUseChoiWitness]

private theorem unitary_choi_trace (U : Matrix System System ℂ) (hU : U * Uᴴ = 1) :
    (twoUseChoiOutput U).trace = 1 := by
  rw [twoUseChoiOutput, Matrix.trace_vecMulVec]
  have hsum (i : System) : (∑ j, U i j * star (U i j)) = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix System System ℂ => M i i) hU
  simp only [dotProduct, twoUseChoiAmplitude, Pi.star_apply, star_div₀, star_ofNat]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : System, (∑ j : System, U i j * star (U i j)) / 16 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 1 := by simp only [hsum]; norm_num

private theorem action_at_input {ι : Type*} [Fintype ι] (C : CollectiveUnitaryMixture ι) :
    C.action twoUseInputDensity = ∑ j, (C.weight j : ℂ) • twoUseChoiOutput (C.unitary j) := by
  unfold CollectiveUnitaryMixture.action
  apply Finset.sum_congr rfl
  intro j _
  rw [twoUseInputDensity, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    twoUseChoiAmplitude_from_input, twoUseChoiOutput]

/-- Saturating the noiseless Choi lower bound forces every positive-weight
branch to attain the product witness and forces the mixture output to commute
with the witness projector. -/
theorem noiseless_choi_equality_conditions {ι : Type*} [Fintype ι]
    (C : CollectiveUnitaryMixture ι)
    (hbound : nuclearNorm
      (schurWithAncilla (collectiveTarget 0) twoUseInputDensity - C.action twoUseInputDensity) ≤
      collectiveGap 0) :
    (∀ j, 0 < C.weight j →
      ((twoUseChoiWitness * twoUseChoiOutput (C.unitary j)).trace).re = (2 + Real.sqrt 3) / 4) ∧
      twoUseChoiWitness * C.action twoUseInputDensity =
        C.action twoUseInputDensity * twoUseChoiWitness := by
  let P := twoUseChoiWitness
  let X := schurWithAncilla (collectiveTarget 0) twoUseInputDensity - C.action twoUseInputDensity
  let c := (2 + Real.sqrt 3) / 4
  let u := fun j => ((P * twoUseChoiOutput (C.unitary j)).trace).re
  have hX : X.IsHermitian := by
    apply Matrix.IsHermitian.sub
    · rw [target_at_input]
      change ((1 / 4 : ℂ) • P)ᴴ = _
      rw [Matrix.conjTranspose_smul, witness_herm]
      simp
    · rw [action_at_input]
      change (∑ j, (C.weight j : ℂ) • twoUseChoiOutput (C.unitary j))ᴴ = _
      rw [Matrix.conjTranspose_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hU : (twoUseChoiOutput (C.unitary j)).IsHermitian :=
        (Matrix.posSemidef_vecMulVec_self_star (twoUseChoiAmplitude (C.unitary j))).isHermitian
      rw [Matrix.conjTranspose_smul, hU.eq]
      simp
  have htrace : X.trace = 0 := by
    simp only [X, target_at_input, action_at_input, Matrix.trace_sub, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, witness_trace, unitary_choi_trace _ (C.unitary_right _),
      mul_one, ← Complex.ofReal_sum, C.total, Complex.ofReal_one]
    norm_num
  have htarget : ((P * schurWithAncilla (collectiveTarget 0) twoUseInputDensity).trace).re = 1 := by
    simp only [target_at_input, P, Matrix.mul_smul, witness_sq,
      Matrix.trace_smul, witness_trace, smul_eq_mul]
    norm_num
  have hlinear : outcomeGap P X = 1 - ∑ j, C.weight j * u j := by
    unfold outcomeGap
    simp only [X, action_at_input, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul, Complex.sub_re, Complex.re_sum,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, u]
    rw [htarget]
  have hu (j) : u j ≤ c := twoUse_unitary_choi_witness_le _ (C.unitary_right j)
  have hs : ∑ j, C.weight j * c = c := by rw [← Finset.sum_mul, C.total, one_mul]
  have hdeficit : 0 ≤ ∑ j, C.weight j * (c - u j) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (C.nonnegative j) (sub_nonneg.mpr (hu j)))
  have hdeficit' : (∑ j, C.weight j * (c - u j)) = c - ∑ j, C.weight j * u j := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hs]
  have hdual := traceNuclear_binary_witness P X witness_herm witness_sq htrace
  change 2 * outcomeGap P X ≤ nuclearNorm X at hdual
  have hgap : collectiveGap 0 = 2 * (1 - c) := by
    have hroot : Real.sqrt (3 : ℝ) ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ)), Real.sqrt_nonneg (3 : ℝ)]
    unfold collectiveGap
    rw [sub_zero, max_eq_right (by linarith : 0 ≤ 1 - Real.sqrt 3 / 2)]
    dsimp [c]
    ring
  change nuclearNorm X ≤ collectiveGap 0 at hbound
  rw [hgap] at hbound
  have hsaturate : (∑ j, C.weight j * (c - u j)) = 0 := by
    rw [hlinear] at hdual
    rw [hdeficit'] at hdeficit ⊢
    linarith only [hdeficit, hdual, hbound]
  have hdual_eq : nuclearNorm X = 2 * outcomeGap P X := by
    rw [hlinear] at hdual ⊢
    rw [hdeficit'] at hsaturate
    linarith only [hdual, hbound, hsaturate]
  refine ⟨?_, ?_⟩
  · intro j hj
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (C.nonnegative j) (sub_nonneg.mpr (hu j)))).mp
      hsaturate j (Finset.mem_univ j)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hj.ne')).symm
  · have ht : outcomeGap ((2 : ℂ) • P - 1) X = 2 * outcomeGap P X := by
      simp [outcomeGap, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_smul, Complex.mul_re, htrace]
    have hcomm := projector_commutes_of_nuclearNorm_eq hX witness_herm witness_sq
      (hdual_eq.trans ht.symm)
    simp only [X, target_at_input, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, sub_right_inj] at hcomm
    exact hcomm

open scoped ComplexConjugate

private theorem diagonal_phase_action
    {m : Type} [Fintype m] [DecidableEq m] (z : System → ℂ)
    (X : Matrix (System × m) (System × m) ℂ) :
    (diagonal z ⊗ₖ (1 : Matrix m m ℂ)) * X * (diagonal z ⊗ₖ (1 : Matrix m m ℂ))ᴴ =
      schurWithAncilla (vecMulVec z (star z)) X := by
  have h : diagonal z ⊗ₖ (1 : Matrix m m ℂ) = diagonal (fun i : System × m => z i.1) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp
  rw [h, Matrix.diagonal_conjTranspose]
  ext i j
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, schurWithAncilla, Matrix.vecMulVec_apply]
  ring

private theorem global_phase_outer (z : System → ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    vecMulVec (fun i => c * z i) (star (fun i => c * z i)) = vecMulVec z (star z) := by
  have hunit : c * star c = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
  ext i j
  change (c * z i) * star (c * z j) = z i * star (z j)
  rw [StarMul.star_mul]
  calc
    _ = (c * star c) * (z i * star (z j)) := by ring
    _ = _ := by rw [hunit, one_mul]

noncomputable def groupedWeight {ι : Type*} [Fintype ι] (C : CollectiveUnitaryMixture ι)
    (k : ι → Fin 12) (r : Fin 12) : ℝ :=
  ∑ j, if k j = r then C.weight j else 0

private theorem groupedWeight_total {ι : Type*} [Fintype ι] (C : CollectiveUnitaryMixture ι)
    (k : ι → Fin 12) : ∑ r, groupedWeight C k r = 1 := by
  unfold groupedWeight
  rw [Finset.sum_comm]
  simp [C.total]

private theorem grouped_reindex {ι : Type*} [Fintype ι] (C : CollectiveUnitaryMixture ι)
    (k : ι → Fin 12) :
    (∑ r, groupedWeight C k r • orbitOuter r) = ∑ j, C.weight j • orbitOuter (k j) := by
  simp only [groupedWeight, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (k j)]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

private theorem action_eq_grouped {ι : Type*} [Fintype ι] (C : CollectiveUnitaryMixture ι)
    (k : ι → Fin 12)
    (hbranches : ∀ j, 0 < C.weight j → ∃ c : ℂ, ‖c‖ = 1 ∧
      C.unitary j = diagonal (fun i => c * tetraCollectivePhase (k j) i))
    {m : Type} [Fintype m] [DecidableEq m] (X : Matrix (System × m) (System × m) ℂ) :
    C.action X = schurWithAncilla (∑ r, groupedWeight C k r • orbitOuter r) X := by
  rw [grouped_reindex, CollectiveUnitaryMixture.action]
  have hterm (j : ι) :
      (C.weight j : ℂ) •
        ((C.unitary j ⊗ₖ (1 : Matrix m m ℂ)) * X * (C.unitary j ⊗ₖ (1 : Matrix m m ℂ))ᴴ) =
      (C.weight j : ℂ) • schurWithAncilla (orbitOuter (k j)) X := by
    by_cases hj : 0 < C.weight j
    · obtain ⟨c, hc, hU⟩ := hbranches j hj
      rw [hU, diagonal_phase_action, global_phase_outer _ _ hc, orbitOuter]
    · have hzero : C.weight j = 0 := le_antisymm (le_of_not_gt hj) (C.nonnegative j)
      simp [hzero]
  simp_rw [hterm]
  ext a b
  simp only [schurWithAncilla, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
    smul_eq_mul, ← mul_assoc, ← Finset.sum_mul]

private theorem compress_commutation (M : Matrix System System ℂ)
    (hcomm : twoUseChoiWitness * lift ((1 / 16 : ℂ) • M) =
      lift ((1 / 16 : ℂ) • M) * twoUseChoiWitness) :
    pTensor * M = M * pTensor := by
  have h' : lift (pTensor * ((1 / 16 : ℂ) • M)) =
      lift (((1 / 16 : ℂ) • M) * pTensor) := by
    simpa only [twoUseChoiWitness, productProjector, pTensor, lift_mul] using hcomm
  have hh := congrArg (fun A : Matrix System System ℂ => (16 : ℂ) • A) (lift_injective h')
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at hh
  norm_num at hh
  exact hh

/-- Choi-bound saturation at zero added noise forces the uniform orbit
weights and the Bell mixture action on every finite ancilla. -/
theorem collective_noiseless_nearest_of_choi_bound {ι : Type*} [Fintype ι]
    (C : CollectiveUnitaryMixture ι)
    (hbound : nuclearNorm
      (schurWithAncilla (collectiveTarget 0) twoUseInputDensity - C.action twoUseInputDensity) ≤
      collectiveGap 0) :
    ∃ k : ι → Fin 12,
      (∀ j, 0 < C.weight j → ∃ c : ℂ, ‖c‖ = 1 ∧
        C.unitary j = diagonal (fun i => c * tetraCollectivePhase (k j) i)) ∧
      (∀ r, groupedWeight C k r = 1 / 12) ∧
      ∀ (m : Type) [Fintype m] [DecidableEq m] (X : Matrix (System × m) (System × m) ℂ),
        C.action X = schurWithAncilla CollectiveUpper.bellMixture.symbol X := by
  classical
  obtain ⟨hsaturation, hcomm⟩ := noiseless_choi_equality_conditions C hbound
  have hcomponents (j : ι) (hj : 0 < C.weight j) :=
    twoUse_unitary_choi_witness_eq_orbit (C.unitary j) (C.unitary_right j) (hsaturation j hj)
  let k : ι → Fin 12 := fun j => if hj : 0 < C.weight j then Classical.choose (hcomponents j hj) else 0
  have hbranches (j : ι) (hj : 0 < C.weight j) : ∃ c : ℂ, ‖c‖ = 1 ∧
      C.unitary j = diagonal (fun i => c * tetraCollectivePhase (k j) i) := by
    simpa [k, hj] using Classical.choose_spec (hcomponents j hj)
  have haction (m : Type) [Fintype m] [DecidableEq m] (X : Matrix (System × m) (System × m) ℂ) :=
    action_eq_grouped C k hbranches X
  rw [haction System twoUseInputDensity, schur_at_input] at hcomm
  have hM := compress_commutation _ hcomm
  have huniform := orbitWeights_uniform (groupedWeight C k) (groupedWeight_total C k) hM
  refine ⟨k, hbranches, huniform, fun m _ _ X => ?_⟩
  rw [haction m X]
  congr 1
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, huniform, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, orbitOuter, Matrix.vecMulVec_apply, Pi.star_apply,
    CollectiveUpper.PhaseMixture.symbol, CollectiveUpper.bellMixture]

private theorem tracePair_submatrix {a b : Type*} [Fintype a] [Fintype b]
    (e : b ≃ a) (Y X : Matrix a a ℂ) :
    tracePair (Y.submatrix e e) (X.submatrix e e) = tracePair Y X := by
  unfold tracePair
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  change ((∑ i : b, (Yᴴ * X) (e i) (e i)).re) =
    ((∑ i : a, (Yᴴ * X) i i).re)
  exact congrArg Complex.re (Equiv.sum_comp e (fun i => (Yᴴ * X) i i))

private theorem contraction_submatrix {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : b ≃ a) (Y : Matrix a a ℂ) (hY : IsContraction Y) :
    IsContraction (Y.submatrix e e) := by
  unfold IsContraction at *
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.submatrix_one_equiv e]
  exact hY.submatrix e

private theorem nuclearNorm_submatrix_le {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : b ≃ a) (X : Matrix a a ℂ) :
    nuclearNorm (X.submatrix e e) ≤ nuclearNorm X := by
  apply nuclearNorm_le
  intro Y hY
  let Z := Y.submatrix e.symm e.symm
  have hZ : Z.submatrix e e = Y := by
    ext i j
    simp [Z, Matrix.submatrix]
  calc
    _ = tracePair (Z.submatrix e e) (X.submatrix e e) := by rw [hZ]
    _ = tracePair Z X := tracePair_submatrix e Z X
    _ ≤ _ := tracePair_le_nuclearNorm (contraction_submatrix e.symm Y hY)

private theorem schur_submatrix_ancilla {a b : Type} (e : b ≃ a)
    (M : Matrix System System ℂ) (X : Matrix (System × a) (System × a) ℂ) :
    let E := Equiv.prodCongr (Equiv.refl System) e
    (schurWithAncilla M X).submatrix E E = schurWithAncilla M (X.submatrix E E) := rfl

private theorem action_submatrix_ancilla {ι a b : Type*} [Fintype ι]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (C : CollectiveUnitaryMixture ι) (e : b ≃ a) (X : Matrix (System × a) (System × a) ℂ) :
    let E := Equiv.prodCongr (Equiv.refl System) e
    (C.action X).submatrix E E = C.action (X.submatrix E E) := by
  dsimp only
  let E := Equiv.prodCongr (Equiv.refl System) e
  have hV (U : Matrix System System ℂ) :
      (U ⊗ₖ (1 : Matrix a a ℂ)).submatrix E E = U ⊗ₖ (1 : Matrix b b ℂ) := by
    ext x y
    simp [Matrix.submatrix, E, Matrix.one_apply, e.injective.eq_iff]
  have hterm (j : ι) :
      let V := C.unitary j ⊗ₖ (1 : Matrix a a ℂ)
      let W := C.unitary j ⊗ₖ (1 : Matrix b b ℂ)
      (V * X * Vᴴ).submatrix E E = W * (X.submatrix E E) * Wᴴ := by
    dsimp only
    rw [← Matrix.submatrix_mul_equiv _ _ E E E, ← Matrix.submatrix_mul_equiv _ _ E E E,
      ← Matrix.conjTranspose_submatrix, hV]
  unfold CollectiveUnitaryMixture.action
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show ((C.unitary j ⊗ₖ (1 : Matrix a a ℂ)) * X *
        (C.unitary j ⊗ₖ (1 : Matrix a a ℂ))ᴴ)
      ((Equiv.prodCongr (Equiv.refl System) e) x) ((Equiv.prodCongr (Equiv.refl System) e) y) =
    ((C.unitary j ⊗ₖ (1 : Matrix b b ℂ)) * X.submatrix E E *
        (C.unitary j ⊗ₖ (1 : Matrix b b ℂ))ᴴ) x y from congrFun (congrFun (hterm j) x) y]

private theorem noiseless_choi_bound_of_fin_ancilla {ι : Type*} [Fintype ι]
    (C : CollectiveUnitaryMixture ι)
    (hbound : ∀ (k : ℕ) (X : Matrix (System × Fin k) (System × Fin k) ℂ),
      nuclearNorm X ≤ 1 →
      nuclearNorm (schurWithAncilla (collectiveTarget 0) X - C.action X) ≤ collectiveGap 0) :
    nuclearNorm (schurWithAncilla (collectiveTarget 0) twoUseInputDensity -
      C.action twoUseInputDensity) ≤ collectiveGap 0 := by
  let e := (Fintype.equivFin System).symm
  let E := Equiv.prodCongr (Equiv.refl System) e
  let Y := twoUseInputDensity.submatrix E E
  have hY : nuclearNorm Y ≤ 1 :=
    (nuclearNorm_submatrix_le E twoUseInputDensity).trans twoUseInputDensity_nuclearNorm.le
  let D := schurWithAncilla (collectiveTarget 0) twoUseInputDensity - C.action twoUseInputDensity
  have hD : (D.submatrix E E).submatrix E.symm E.symm = D := by
    ext i j
    simp [Matrix.submatrix]
  have h := hbound (Fintype.card System) Y hY
  have h' : nuclearNorm (D.submatrix E E) ≤ collectiveGap 0 := by
    change nuclearNorm
      ((schurWithAncilla (collectiveTarget 0) twoUseInputDensity).submatrix E E -
        (C.action twoUseInputDensity).submatrix E E) ≤ collectiveGap 0
    have hS : (schurWithAncilla (collectiveTarget 0) twoUseInputDensity).submatrix E E =
        schurWithAncilla (collectiveTarget 0) Y :=
      schur_submatrix_ancilla e (collectiveTarget 0) twoUseInputDensity
    have hA : (C.action twoUseInputDensity).submatrix E E = C.action Y :=
      action_submatrix_ancilla C e twoUseInputDensity
    rwa [hS, hA]
  have hk := (nuclearNorm_submatrix_le E.symm (D.submatrix E E)).trans h'
  rwa [hD] at hk

/-- Any finite collective mixed-unitary competitor attaining the exact
noiseless diamond bound is the Bell phase mixture as a channel. -/
theorem collective_noiseless_diamond_nearest_unique {ι : Type*} [Fintype ι]
    (C : CollectiveUnitaryMixture ι)
    (hbound : ∀ (k : ℕ) (X : Matrix (System × Fin k) (System × Fin k) ℂ),
      nuclearNorm X ≤ 1 →
      nuclearNorm (schurWithAncilla (collectiveTarget 0) X - C.action X) ≤ collectiveGap 0) :
    ∃ k : ι → Fin 12,
      (∀ j, 0 < C.weight j → ∃ c : ℂ, ‖c‖ = 1 ∧
        C.unitary j = diagonal (fun i => c * tetraCollectivePhase (k j) i)) ∧
      (∀ r, groupedWeight C k r = 1 / 12) ∧
      ∀ (m : Type) [Fintype m] [DecidableEq m] (X : Matrix (System × m) (System × m) ℂ),
        C.action X = schurWithAncilla CollectiveUpper.bellMixture.symbol X :=
  collective_noiseless_nearest_of_choi_bound C (noiseless_choi_bound_of_fin_ancilla C hbound)

/-- The Bell orbit mixture itself attains the variational diamond minimum
on the entire finite-ancilla nuclear unit ball at zero added noise. -/
theorem collective_bell_noiseless_attains
    (k : ℕ) (X : Matrix (System × Fin k) (System × Fin k) ℂ)
    (hX : nuclearNorm X ≤ 1) :
    nuclearNorm (schurWithAncilla (collectiveTarget 0) X -
      schurWithAncilla CollectiveUpper.bellMixture.symbol X) ≤ collectiveGap 0 := by
  obtain ⟨ι, inst, C, hC⟩ := collective_distance_upper 0 (by norm_num) (by norm_num)
  letI := inst
  obtain ⟨_, _, _, haction⟩ := collective_noiseless_diamond_nearest_unique C hC
  simpa only [haction (Fin k) X] using hC k X hX

#print axioms noiseless_choi_equality_conditions
#print axioms collective_noiseless_nearest_of_choi_bound
#print axioms collective_noiseless_diamond_nearest_unique
#print axioms collective_bell_noiseless_attains

end CollectiveNearest
end FixedMarginal
