import FixedMarginal.ThirdUseChannel
import FixedMarginal.SaturatedChannelBridge
import FixedMarginal.HelstromEquality

open Matrix
open scoped Matrix Kronecker BigOperators ComplexOrder

namespace ChannelEffects

open FixedMarginal FixedMarginal.SaturatedChannelBridge FixedMarginal.TraceDual

abbrev Sector := FixedMarginal.SaturatedEquality.Sector
abbrev Space := Index × Index
abbrev Choi := Matrix Space Space ℂ

private theorem embedding_isometry {α : Type*} [Fintype α] [DecidableEq α] :
    (thirdUseEmbedding : Matrix (α × α) α ℂ)ᴴ * (thirdUseEmbedding : Matrix (α × α) α ℂ) = (1 : Matrix α α ℂ) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, thirdUseEmbedding,
    Matrix.one_apply, Prod.mk.injEq, eq_comm]

private theorem lift_mul (P Q : CubeMatrix) :
    thirdUseLift P * thirdUseLift Q = thirdUseLift (P * Q) := by
  unfold thirdUseLift
  calc
    _ = thirdUseEmbedding * (P * ((thirdUseEmbedding : Matrix Space Index ℂ)ᴴ *
        thirdUseEmbedding) * Q) * thirdUseEmbeddingᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [embedding_isometry, Matrix.mul_one]

private theorem lift_trace (P : CubeMatrix) : (thirdUseLift P).trace = P.trace := by
  rw [thirdUseLift, Matrix.trace_mul_comm, ← Matrix.mul_assoc, embedding_isometry, Matrix.one_mul]

private theorem lift_herm (P : CubeMatrix) (h : Pᴴ = P) : (thirdUseLift P)ᴴ = thirdUseLift P := by
  simp [thirdUseLift, Matrix.conjTranspose_mul, Matrix.mul_assoc, h]

private theorem projection_positive {A : Choi} (hA : Aᴴ = A) (hAA : A * A = A) :
    A.PosSemidef := by
  simpa only [hA, hAA] using Matrix.posSemidef_self_mul_conjTranspose A

noncomputable def remainder : Choi := 1 - thirdUseLift (1 : CubeMatrix)

theorem remainder_positive : remainder.PosSemidef := by
  apply projection_positive
  · simp [remainder, lift_herm]
  · simp [remainder, sub_mul, mul_sub, lift_mul]

private def sectorEquiv : (Fin 2 × Fin 2 × Fin 2) ≃ Sector where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun s := (s 0, s 1, s 2)
  left_inv x := by rcases x with ⟨a,b,c⟩; rfl
  right_inv s := by funext i; fin_cases i <;> rfl

private theorem sectorSum {R : Type*} [AddCommMonoid R] (f : Sector → R) :
    ∑ s, f s = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f ![a,b,c] := by
  rw [← Equiv.sum_comp sectorEquiv f]
  simp only [Fintype.sum_prod_type, sectorEquiv, Equiv.coe_fn_mk]

private noncomputable def localP (b : Fin 2) : FourMatrix :=
  if b = 0 then tetraP else 1 - tetraP

private theorem sector_eq (s : Sector) :
    sectorProjection s = localP (s 0) ⊗ₖ (localP (s 1) ⊗ₖ localP (s 2)) := rfl

private theorem local_herm (b : Fin 2) : (localP b)ᴴ = localP b := by
  by_cases h : b = 0 <;> simp [localP, h, tetraP_herm]

private theorem local_sq (b : Fin 2) : localP b * localP b = localP b := by
  by_cases h : b = 0 <;>
    simp [localP, h, sub_mul, mul_sub, tetraP_sq]

theorem sector_herm (s : Sector) : (sectorProjection s)ᴴ = sectorProjection s := by
  simp [sector_eq, Matrix.conjTranspose_kronecker, local_herm]

theorem sector_sq (s : Sector) : sectorProjection s * sectorProjection s = sectorProjection s := by
  simp [sector_eq, ← Matrix.mul_kronecker_mul, local_sq]

theorem sector_complete : ∑ s, sectorProjection s = (1 : CubeMatrix) := by
  rw [sectorSum]
  ext i j
  have hid : (1 : CubeMatrix) = (1 : FourMatrix) ⊗ₖ ((1 : FourMatrix) ⊗ₖ (1 : FourMatrix)) := by simp
  rw [hid]
  simp [Fin.sum_univ_two, sector_eq, localP, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.ext_iff, mul_ite, ite_and]
  split_ifs <;> ring

/-- Report the complement of the correlated subspace as a uniform sector. -/
noncomputable def effect (s : Sector) : Choi :=
  thirdUseLift (sectorProjection s) + (1 / 8 : ℝ) • remainder

theorem effect_positive (s : Sector) : (effect s).PosSemidef := by
  have hp : (thirdUseLift (sectorProjection s)).PosSemidef :=
    projection_positive (lift_herm _ (sector_herm s)) (by rw [lift_mul, sector_sq])
  have hr : ((1 / 8 : ℝ) • remainder).PosSemidef := by
    refine ⟨?_, fun v => ?_⟩
    · simp [Matrix.IsHermitian, remainder, lift_herm]
    · rw [Matrix.smul_mulVec, dotProduct_smul]
      exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (remainder_positive.2 v)
  exact hp.add hr

theorem effect_complete : ∑ s, effect s = 1 := by
  classical
  simp only [effect, Finset.sum_add_distrib]
  have h₁ : ∑ s, thirdUseLift (sectorProjection s) = thirdUseLift (1 : CubeMatrix) := by
    simp only [thirdUseLift, ← Matrix.mul_sum, ← Matrix.sum_mul, sector_complete]
  have h₂ : (∑ _ : Sector, (1 / 8 : ℝ) • remainder) = remainder := by
    rw [← Finset.sum_smul]
    norm_num [Fintype.card_fun]
  rw [h₁, h₂, remainder]
  abel

theorem choi_unitary_trace (U : CubeMatrix) (hU : U * Uᴴ = 1) :
    (thirdUseUnitaryOutput U).trace = 1 := by
  let A := U ⊗ₖ (1 : CubeMatrix)
  have hA : Aᴴ * A = 1 := by
    dsimp [A]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_eq_one_comm.mp hU, Matrix.one_mul]
    exact Matrix.one_kronecker_one
  change (A * thirdUseDensity * Aᴴ).trace = 1
  rw [Matrix.trace_mul_cycle, hA, Matrix.one_mul, thirdUseDensity_trace]
  norm_num [Fintype.card_prod]

theorem choi_unitary_positive (U : CubeMatrix) : (thirdUseUnitaryOutput U).PosSemidef :=
  thirdUseDensity_positive.mul_mul_conjTranspose_same _

private theorem lift_unitary_probability (P U : CubeMatrix) :
    let d := fun i => U i i
    ((thirdUseLift P * thirdUseUnitaryOutput U).trace).re =
      (star d ⬝ᵥ P *ᵥ d).re / 64 := by
  dsimp only
  let A := U ⊗ₖ (1 : CubeMatrix)
  let ψ := A *ᵥ thirdUseInput
  have hvector (x : Space) : ψ x = U x.1 x.2 / 8 := by
    rcases x with ⟨a, b⟩
    change (_ *ᵥ _) _ = _
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp [A, thirdUseInput, Matrix.one_apply, div_eq_mul_inv]
  have hcompress : (thirdUseEmbedding : Matrix Space Index ℂ)ᴴ *ᵥ ψ =
      (1 / 8 : ℂ) • (fun i => U i i) := by
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, thirdUseEmbedding,
      hvector, Finset.sum_ite_eq', div_eq_mul_inv, mul_comm]
  have houtput : thirdUseUnitaryOutput U = vecMulVec ψ (star ψ) := by
    change A * vecMulVec thirdUseInput (star thirdUseInput) * Aᴴ = _
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  rw [houtput, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [thirdUseLift, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hstar := Matrix.star_mulVec (thirdUseEmbedding : Matrix Space Index ℂ)ᴴ ψ
  rw [Matrix.conjTranspose_conjTranspose] at hstar
  rw [← hstar, hcompress, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
  simp
  ring

noncomputable def born (E ρ : Choi) : ℝ := (E * ρ).trace.re

set_option maxRecDepth 4096 in
theorem unitary_sector_probability (U : CubeMatrix) (hU : U * Uᴴ = 1) (s : Sector) :
    let d := fun i => U i i
    born (effect s) (thirdUseUnitaryOutput U) =
      (star d ⬝ᵥ sectorProjection s *ᵥ d).re / 64 +
      (1 - (∑ i, Complex.normSq (d i)) / 64) / 8 := by
  dsimp [born, effect, remainder]
  simp only [add_mul, smul_mul_assoc, sub_mul, Matrix.one_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, Complex.add_re, Complex.sub_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, lift_unitary_probability, choi_unitary_trace _ hU, Complex.one_re,
    Matrix.one_mulVec]
  have hsum : (star (fun i => U i i) ⬝ᵥ (fun i => U i i)).re =
      ∑ i, Complex.normSq (U i i) := by
    simp [dotProduct, Pi.star_apply, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.sq_norm]
  rw [hsum]
  ring

private theorem sum_effect_positive (I : Finset Sector) :
    (∑ s ∈ I, effect s).PosSemidef := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Choi).PosSemidef)
  | insert s I hs ih => simpa [Finset.sum_insert hs] using (effect_positive s).add ih

/-- Measuring the eight effects contracts the unhalved trace distance. -/
theorem sector_l1_le_nuclearNorm (ρ σ : Choi) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (tρ : ρ.trace = 1) (tσ : σ.trace = 1) :
    ∑ s, |born (effect s) ρ - born (effect s) σ| ≤ nuclearNorm (ρ - σ) := by
  classical
  let Δ := fun s => born (effect s) (ρ - σ)
  let I := Finset.univ.filter fun s => 0 ≤ Δ s
  let J := Finset.univ.filter fun s => ¬ 0 ≤ Δ s
  let E := ∑ s ∈ I, effect s
  have hpartition : ∀ (G : Type) [AddCommMonoid G] (f : Sector → G),
      (∑ s ∈ I, f s) + ∑ s ∈ J, f s = ∑ s, f s := by
    intro G _ f
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hE : IsEffect E := by
    refine ⟨sum_effect_positive I, ?_⟩
    have hc : 1 - E = ∑ s ∈ J, effect s := by
      have h := hpartition Choi effect
      rw [effect_complete] at h
      exact sub_eq_of_eq_add' h.symm
    rw [hc]
    exact sum_effect_positive J
  have hb (K : Finset Sector) :
      born (∑ s ∈ K, effect s) (ρ - σ) = ∑ s ∈ K, Δ s := by
    simp [born, Δ, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have hz : ∑ s, Δ s = 0 := by
    rw [← hb Finset.univ, effect_complete]
    simp [born, Matrix.trace_sub, tρ, tσ]
  have ha : ∑ s, |Δ s| = 2 * born E (ρ - σ) := by
    rw [← hpartition ℝ (fun s => |Δ s|)]
    have hI : (∑ s ∈ I, |Δ s|) = ∑ s ∈ I, Δ s := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [abs_of_nonneg (Finset.mem_filter.mp hs).2]
    have hJ : (∑ s ∈ J, |Δ s|) = -∑ s ∈ J, Δ s := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      rw [abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hs).2)]
    rw [hI, hJ]
    change _ = 2 * born (∑ s ∈ I, effect s) (ρ - σ)
    rw [hb]
    linarith only [hpartition ℝ Δ, hz]
  have hgap := (density_outcomeGap_isGreatest hρ hσ tρ tσ).2
    (show outcomeGap E (ρ - σ) ∈ _ from ⟨E, hE, rfl⟩)
  change born E (ρ - σ) ≤ _ at hgap
  have hs (s : Sector) : born (effect s) ρ - born (effect s) σ = Δ s := by
    simp [born, Δ, Matrix.mul_sub, Matrix.trace_sub]
  simp_rw [hs]
  rw [ha]
  exact (by linarith only [hgap] : _ ≤ hermitianTraceNorm
    (hρ.isHermitian.sub hσ.isHermitian)).trans
      (hermitianTraceNorm_le_nuclearNorm (hρ.isHermitian.sub hσ.isHermitian))

private theorem lift_apply (M : CubeMatrix) (x y : Space) :
    thirdUseLift M x y = if x.1 = x.2 ∧ y.1 = y.2 then M x.1 y.1 else 0 := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  by_cases hab : a = b <;> by_cases hcd : c = d
  · subst b
    subst d
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · have hy (i : Index) : ¬ (c = i ∧ d = i) := fun h => hcd (h.1.trans h.2.symm)
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, hy, hcd]
  · have hx (i : Index) : ¬ (a = i ∧ b = i) := fun h => hab (h.1.trans h.2.symm)
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, hx, hab]
  · have hy (i : Index) : ¬ (c = i ∧ d = i) := fun h => hcd (h.1.trans h.2.symm)
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, hy, hab]

private noncomputable def localDensity (a : ℝ) : FourMatrix :=
  ((a : ℂ) / 2) • tetraP + ((1 - (a : ℂ)) / 2) • (1 - tetraP)

private theorem localDensity_eq (a : ℝ) :
    localDensity a = (1 / 4 : ℂ) • radialSymbol (2 * a - 1) := by
  ext i j
  simp [localDensity, tetraP, tetraGram, radialSymbol, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.sub_apply]
  ring

private theorem local_born (a : ℝ) (b : Fin 2) :
    (localP b * localDensity a).trace = if b = 0 then (a : ℂ) else 1 - (a : ℂ) := by
  have hQ : (1 - tetraP : FourMatrix).trace = 2 := by
    simp [Matrix.trace, tetraP_diag, Matrix.sub_apply]
    norm_num
  have hP : tetraP.trace = 2 := by
    norm_num [Matrix.trace, tetraP_diag, Fin.sum_univ_four]
  have h₁ : tetraP * (1 - tetraP) = 0 := by simp [mul_sub, tetraP_sq]
  have h₂ : (1 - tetraP) * tetraP = 0 := by simp [sub_mul, tetraP_sq]
  have hQQ : (1 - tetraP) * (1 - tetraP) = 1 - tetraP := by
    simp [sub_mul, mul_sub, tetraP_sq]
  by_cases h : b = 0
  · simp [localP, h, localDensity, mul_add, tetraP_sq, h₁, Matrix.trace_smul, hP]
  · simp [localP, h, localDensity, mul_add, h₂, hQQ, Matrix.trace_smul, hQ]

/-- Normalized Choi output of the tensor cube of the tetrahedral radial channel.
The phase weight in its local P block is a. -/
noncomputable def targetOutput (a : ℝ) : Choi :=
  schurWithAncilla (radialSymbol (2*a-1) ⊗ₖ
    (radialSymbol (2*a-1) ⊗ₖ radialSymbol (2*a-1))) thirdUseDensity

private theorem targetOutput_eq (a : ℝ) :
    targetOutput a = thirdUseLift (localDensity a ⊗ₖ (localDensity a ⊗ₖ localDensity a)) := by
  ext x y
  rw [lift_apply]
  by_cases hx : x.1 = x.2 <;> by_cases hy : y.1 = y.2 <;>
    simp [targetOutput, schurWithAncilla, thirdUseDensity, thirdUseInput, hx, hy,
      Matrix.vecMulVec_apply, localDensity_eq, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul, star_ofNat]; ring

set_option maxRecDepth 4096 in
theorem target_sector_probability (a : ℝ) (s : Sector) :
    born (effect s) (targetOutput a) = targetSector a s := by
  rw [targetOutput_eq]
  let D := localDensity a ⊗ₖ (localDensity a ⊗ₖ localDensity a)
  have hzero : remainder * thirdUseLift D = 0 := by
    simp [remainder, sub_mul, lift_mul]
  change ((thirdUseLift (sectorProjection s) + (1 / 8 : ℝ) • remainder) *
    thirdUseLift D).trace.re = _
  rw [add_mul, smul_mul_assoc, hzero, smul_zero, add_zero, lift_mul, lift_trace, sector_eq]
  simp only [D, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, local_born]
  change _ = (if s 0 = 0 then a else 1-a) * (if s 1 = 0 then a else 1-a) *
    (if s 2 = 0 then a else 1-a)
  by_cases h₀ : s 0 = 0 <;> by_cases h₁ : s 1 = 0 <;> by_cases h₂ : s 2 = 0 <;>
    simp [h₀, h₁, h₂, Complex.mul_re, mul_assoc]

theorem born_mixture {ι : Type*} [Fintype ι] (E : Choi) (p : ι → ℝ) (ρ : ι → Choi) :
    born E (∑ j, p j • ρ j) = ∑ j, p j * born E (ρ j) := by
  simp only [born, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

#print axioms target_sector_probability
#print axioms born_mixture
#print axioms sector_l1_le_nuclearNorm
#print axioms unitary_sector_probability
#print axioms effect_positive
#print axioms effect_complete

end ChannelEffects
