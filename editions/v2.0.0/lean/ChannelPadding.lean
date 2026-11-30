import ChannelFinalBridge

/-! A fixed computational-basis spectator preserves the physical three-use witness. -/

open Matrix
open scoped Matrix Kronecker BigOperators ComplexOrder MatrixOrder

namespace ChannelPadding

open FixedMarginal FixedMarginal.SaturatedChannelBridge
open FixedMarginal.TraceDual FixedMarginal.PhaseMixtureRecovery
open ChannelEffects (Sector)

variable {β : Type*} [Fintype β] [DecidableEq β]

abbrev PaddedSpace (β : Type*) := (Index × β) × Index

abbrev PaddedChoi (β : Type*) := Matrix (PaddedSpace β) (PaddedSpace β) ℂ

private def fiberMap (s : β) (x : ChannelEffects.Space) : PaddedSpace β :=
  ((x.1, s), x.2)

def spectatorEmbedding (s : β) : Matrix (PaddedSpace β) ChannelEffects.Space ℂ :=
  fun x y => if x = fiberMap s y then 1 else 0

private theorem embedding_adj_mulVec (s : β) (v : PaddedSpace β → ℂ)
    (x : ChannelEffects.Space) :
    ((spectatorEmbedding s)ᴴ *ᵥ v) x = v (fiberMap s x) := by
  simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, spectatorEmbedding, ite_mul]

theorem spectatorEmbedding_isometry (s : β) :
    (spectatorEmbedding s)ᴴ * spectatorEmbedding s = 1 := by
  ext x y
  change ((spectatorEmbedding s)ᴴ *ᵥ (fun z => spectatorEmbedding s z y)) x = _
  rw [embedding_adj_mulVec]
  simp [spectatorEmbedding, fiberMap, Matrix.one_apply, Prod.ext_iff]

noncomputable def embedChoi (s : β) (M : ChannelEffects.Choi) : PaddedChoi β :=
  spectatorEmbedding s * M * (spectatorEmbedding s)ᴴ

private theorem embedChoi_trace (s : β) (M : ChannelEffects.Choi) :
    (embedChoi s M).trace = M.trace := by
  rw [embedChoi, Matrix.trace_mul_comm, ← Matrix.mul_assoc, spectatorEmbedding_isometry,
    Matrix.one_mul]

private theorem embedChoi_mul (s : β) (M N : ChannelEffects.Choi) :
    embedChoi s M * embedChoi s N = embedChoi s (M * N) := by
  unfold embedChoi
  calc
    _ = spectatorEmbedding s * (M *
        ((spectatorEmbedding s)ᴴ * spectatorEmbedding s) * N) *
        (spectatorEmbedding s)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [spectatorEmbedding_isometry, Matrix.mul_one]

omit [Fintype β] in
private theorem embedding_apply (s : β) (x : PaddedSpace β) (y : ChannelEffects.Space) :
    spectatorEmbedding s x y =
      if x.1.2 = s then if (x.1.1, x.2) = y then 1 else 0 else 0 := by
  rcases x with ⟨⟨i, t⟩, j⟩
  rcases y with ⟨k, l⟩
  by_cases ht : t = s <;> simp [spectatorEmbedding, fiberMap, Prod.mk.injEq, ht]

omit [Fintype β] in
private theorem embedChoi_apply (s : β) (M : ChannelEffects.Choi)
    (x y : PaddedSpace β) :
    embedChoi s M x y = if x.1.2 = s ∧ y.1.2 = s then M (x.1.1, x.2) (y.1.1, y.2) else 0 := by
  have hleft (z : ChannelEffects.Space) :
      (spectatorEmbedding s * M) x z =
        if x.1.2 = s then M (x.1.1, x.2) z else 0 := by
    rw [Matrix.mul_apply]
    by_cases hx : x.1.2 = s <;>
      simp [embedding_apply, hx, ite_mul, Finset.sum_ite_eq]
  unfold embedChoi
  rw [Matrix.mul_apply]
  simp_rw [hleft, Matrix.conjTranspose_apply, embedding_apply]
  by_cases hx : x.1.2 = s <;> by_cases hy : y.1.2 = s <;>
    simp [hx, hy, mul_ite, Finset.sum_ite_eq]

/-- The input is the active 64-dimensional Choi state and the chosen basis spectator. -/
noncomputable def paddedDensity (s : β) : PaddedChoi β :=
  embedChoi s thirdUseDensity

theorem paddedDensity_trace (s : β) : (paddedDensity s).trace = 1 := by
  rw [paddedDensity, embedChoi_trace, thirdUseDensity_trace]
  norm_num [Fintype.card_prod]

theorem paddedDensity_positive (s : β) : (paddedDensity s).PosSemidef :=
  thirdUseDensity_positive.mul_mul_conjTranspose_same _

theorem paddedDensity_nuclearNorm (s : β) : nuclearNorm (paddedDensity s) = 1 := by
  let v := spectatorEmbedding s *ᵥ (thirdUseInput : ChannelEffects.Space → ℂ)
  have hv : paddedDensity s = vecMulVec v (star v) := by
    unfold paddedDensity embedChoi thirdUseDensity
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  have hunit : star v ⬝ᵥ v = 1 := by
    simpa [hv, Matrix.trace_vecMulVec, dotProduct_comm] using paddedDensity_trace s
  rw [hv, pureDensity_nuclearNorm_eq_one _ hunit]

/-- Arbitrary joint unitary on the active and spectator systems, with identity on the reference. -/
noncomputable def paddedUnitaryOutput (s : β) (U : Matrix (Index × β) (Index × β) ℂ) :
    PaddedChoi β :=
  (U ⊗ₖ (1 : CubeMatrix)) * paddedDensity s * (U ⊗ₖ (1 : CubeMatrix))ᴴ

theorem paddedUnitaryOutput_trace (s : β) (U : Matrix (Index × β) (Index × β) ℂ)
    (hU : U * Uᴴ = 1) : (paddedUnitaryOutput s U).trace = 1 := by
  let A := U ⊗ₖ (1 : CubeMatrix)
  have hA : Aᴴ * A = 1 := by
    dsimp [A]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_eq_one_comm.mp hU, Matrix.one_mul]
    exact Matrix.one_kronecker_one
  change (A * paddedDensity s * Aᴴ).trace = 1
  rw [Matrix.trace_mul_cycle, hA, Matrix.one_mul, paddedDensity_trace]

theorem paddedUnitaryOutput_positive (s : β) (U : Matrix (Index × β) (Index × β) ℂ) :
    (paddedUnitaryOutput s U).PosSemidef :=
  (paddedDensity_positive s).mul_mul_conjTranspose_same _

private noncomputable def paddedInput (s : β) : PaddedSpace β → ℂ :=
  spectatorEmbedding s *ᵥ (thirdUseInput : ChannelEffects.Space → ℂ)

omit [Fintype β] in
private theorem paddedInput_apply (s : β) (x : PaddedSpace β) :
    paddedInput s x = if x.1.2 = s ∧ x.1.1 = x.2 then 1 / 8 else 0 := by
  rw [paddedInput, Matrix.mulVec, dotProduct]
  by_cases hx : x.1.2 = s
  · simp_rw [embedding_apply, if_pos hx, ite_mul, one_mul, zero_mul]
    simp [thirdUseInput, hx]
  · simp [embedding_apply, hx]

omit [Fintype β] in
private theorem paddedDensity_eq (s : β) :
    paddedDensity s = vecMulVec (paddedInput s) (star (paddedInput s)) := by
  unfold paddedDensity embedChoi thirdUseDensity paddedInput
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

noncomputable def paddedEmbedding (s : β) : Matrix (PaddedSpace β) Index ℂ :=
  spectatorEmbedding s * (thirdUseEmbedding : Matrix ChannelEffects.Space Index ℂ)

private noncomputable def paddedLift (s : β) (M : CubeMatrix) : PaddedChoi β :=
  paddedEmbedding s * M * (paddedEmbedding s)ᴴ

omit [Fintype β] in
private theorem paddedLift_eq (s : β) (M : CubeMatrix) :
    paddedLift s M = embedChoi s (thirdUseLift M) := by
  simp [paddedLift, paddedEmbedding, embedChoi, thirdUseLift, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

/-- Uniform complement is assigned on the full output, including spectator leakage. -/
noncomputable def effect (s : β) (k : Sector) : PaddedChoi β :=
  embedChoi s (ChannelEffects.effect k) + (1 / 8 : ℝ) • (1 - embedChoi s 1)

set_option maxRecDepth 4096 in
omit [Fintype β] in
theorem effect_eq (s : β) (k : Sector) :
    effect s k = paddedLift s (sectorProjection k) + (1 / 8 : ℝ) • (1 - paddedLift s 1) := by
  rw [effect, ChannelEffects.effect, ChannelEffects.remainder, paddedLift_eq, paddedLift_eq]
  simp only [embedChoi, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul]
  rw [add_assoc, ← smul_add]
  abel

theorem effect_positive (s : β) (k : Sector) : (effect s k).PosSemidef := by
  have hp : (embedChoi s (ChannelEffects.effect k)).PosSemidef :=
    (ChannelEffects.effect_positive k).mul_mul_conjTranspose_same _
  let R := (1 : PaddedChoi β) - embedChoi s 1
  have hR : Rᴴ = R := by
    simp [R, embedChoi, Matrix.conjTranspose_mul]
  have hRR : R * R = R := by
    simp [R, Matrix.sub_mul, Matrix.mul_sub, embedChoi_mul]
  have hpos : R.PosSemidef := by
    simpa only [hR, hRR] using Matrix.posSemidef_self_mul_conjTranspose R
  exact hp.add (hpos.smul (by norm_num : (0 : ℝ) ≤ 1 / 8))

omit [Fintype β] in
theorem effect_complete (s : β) : ∑ k, effect s k = 1 := by
  simp only [effect, Finset.sum_add_distrib]
  have h₁ : ∑ k, embedChoi s (ChannelEffects.effect k) = embedChoi s 1 := by
    simp only [embedChoi, ← Matrix.mul_sum, ← Matrix.sum_mul, ChannelEffects.effect_complete]
  have h₂ : (∑ _ : Sector, (1 / 8 : ℝ) • ((1 : PaddedChoi β) - embedChoi s 1)) =
      1 - embedChoi s 1 := by
    rw [← Finset.sum_smul]
    norm_num [Fintype.card_fun]
  rw [h₁, h₂]
  abel

noncomputable def born (E ρ : PaddedChoi β) : ℝ := (E * ρ).trace.re

private theorem padded_unitary_vector (s : β) (U : Matrix (Index × β) (Index × β) ℂ)
    (x : PaddedSpace β) :
    ((U ⊗ₖ (1 : CubeMatrix)) *ᵥ paddedInput s) x = U x.1 (x.2, s) / 8 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner (y : Index × β) :
      (∑ z : Index, (U ⊗ₖ (1 : CubeMatrix)) x (y, z) * paddedInput s (y, z)) =
        if y = (x.2, s) then U x.1 y / 8 else 0 := by
    simp_rw [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), paddedInput_apply]
    simp [Prod.ext_iff, and_comm, mul_ite, div_eq_mul_inv]
  simp_rw [hinner]
  simp

private theorem padded_lift_unitary (s : β) (P : CubeMatrix)
    (U : Matrix (Index × β) (Index × β) ℂ) :
    let d := fun i => U (i, s) (i, s)
    born (paddedLift s P) (paddedUnitaryOutput s U) = (star d ⬝ᵥ P *ᵥ d).re / 64 := by
  dsimp only
  let A := U ⊗ₖ (1 : CubeMatrix)
  let ψ := A *ᵥ paddedInput s
  have hfiber : (spectatorEmbedding s)ᴴ *ᵥ ψ =
      fun x : ChannelEffects.Space => U (x.1, s) (x.2, s) / 8 := by
    funext x
    rw [embedding_adj_mulVec]
    exact padded_unitary_vector s U (fiberMap s x)
  have hcompress : (paddedEmbedding s)ᴴ *ᵥ ψ =
      (1 / 8 : ℂ) • (fun i => U (i, s) (i, s)) := by
    rw [paddedEmbedding, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, hfiber]
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, thirdUseEmbedding,
      Finset.sum_ite_eq', div_eq_mul_inv, mul_comm]
  have houtput : paddedUnitaryOutput s U = vecMulVec ψ (star ψ) := by
    unfold paddedUnitaryOutput
    rw [paddedDensity_eq, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  rw [born, houtput, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [paddedLift, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hstar := Matrix.star_mulVec (paddedEmbedding s)ᴴ ψ
  rw [Matrix.conjTranspose_conjTranspose] at hstar
  rw [← hstar, hcompress, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
  simp
  ring

/-- All rows of the full joint unitary are allowed. The accepted amplitudes are
only its diagonal entries on the occupied spectator fiber. -/
theorem unitary_sector_probability (s : β) (U : Matrix (Index × β) (Index × β) ℂ)
    (hU : U * Uᴴ = 1) (k : Sector) :
    born (effect s k) (paddedUnitaryOutput s U) =
      recoveredSector (fun i => U (i, s) (i, s)) k := by
  rw [effect_eq]
  simp only [born, add_mul, smul_mul_assoc, sub_mul, Matrix.one_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, Complex.add_re, Complex.sub_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, paddedUnitaryOutput_trace _ _ hU, Complex.one_re]
  change born (paddedLift s (sectorProjection k)) (paddedUnitaryOutput s U) +
    (1 / 8) * (1 - born (paddedLift s 1) (paddedUnitaryOutput s U)) = _
  rw [padded_lift_unitary, padded_lift_unitary, Matrix.one_mulVec]
  have hsum : (star (fun i => U (i, s) (i, s)) ⬝ᵥ (fun i => U (i, s) (i, s))).re =
      ∑ i, ‖U (i, s) (i, s)‖ ^ 2 := by
    simp [dotProduct, Pi.star_apply, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [hsum]
  unfold recoveredSector
  ring

/-- A product Schur channel on the active and spectator systems. The occupied
spectator diagonal, rather than its other matrix entries, determines this output. -/
noncomputable def paddedTarget (a : ℝ) (s : β) (D : Matrix β β ℂ) : PaddedChoi β :=
  schurWithAncilla (ChannelFinalBridge.targetSymbol a ⊗ₖ D) (paddedDensity s)

omit [Fintype β] in
theorem paddedTarget_eq (a : ℝ) (s : β) (D : Matrix β β ℂ) (hD : D s s = 1) :
    paddedTarget a s D = embedChoi s (ChannelEffects.targetOutput a) := by
  ext x y
  change (ChannelFinalBridge.targetSymbol a ⊗ₖ D) x.1 y.1 *
    embedChoi s thirdUseDensity x y = embedChoi s (ChannelEffects.targetOutput a) x y
  rw [embedChoi_apply, embedChoi_apply]
  by_cases h : x.1.2 = s ∧ y.1.2 = s
  · rw [if_pos h, if_pos h, Matrix.kroneckerMap_apply, h.1, h.2, hD, mul_one]
    rfl
  · simp [h]

theorem target_sector_probability (a : ℝ) (s : β) (D : Matrix β β ℂ) (hD : D s s = 1)
    (k : Sector) : born (effect s k) (paddedTarget a s D) = targetSector a k := by
  rw [paddedTarget_eq a s D hD, effect, born, Matrix.add_mul, Matrix.smul_mul,
    Matrix.sub_mul, Matrix.one_mul, embedChoi_mul, embedChoi_mul, Matrix.one_mul, sub_self,
    smul_zero, add_zero, embedChoi_trace]
  exact ChannelEffects.target_sector_probability a k

private theorem padded_target_positive (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1)
    (s : β) (D : Matrix β β ℂ) (hD : D s s = 1) : (paddedTarget a s D).PosSemidef := by
  rw [paddedTarget_eq a s D hD]
  exact (ChannelFinalBridge.target_positive a ha ha1).mul_mul_conjTranspose_same _

private theorem padded_target_trace (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1)
    (s : β) (D : Matrix β β ℂ) (hD : D s s = 1) : (paddedTarget a s D).trace = 1 := by
  rw [paddedTarget_eq a s D hD, embedChoi_trace, ChannelFinalBridge.target_trace a ha ha1]

noncomputable def paddedMix {R : Type*} [Fintype R] (s : β)
    (p : R → ℝ) (U : R → Matrix (Index × β) (Index × β) ℂ) : PaddedChoi β :=
  ∑ r, p r • paddedUnitaryOutput s (U r)

private theorem padded_mix_positive {R : Type*} [Fintype R] (s : β)
    (p : R → ℝ) (U : R → Matrix (Index × β) (Index × β) ℂ) (hp : ∀ r, 0 ≤ p r) :
    (paddedMix s p U).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  exact Finset.sum_nonneg (fun r _ =>
    ((paddedUnitaryOutput_positive s (U r)).smul (hp r)).nonneg)

private theorem padded_mix_trace {R : Type*} [Fintype R] (s : β)
    (p : R → ℝ) (U : R → Matrix (Index × β) (Index × β) ℂ) (htotal : ∑ r, p r = 1)
    (hU : ∀ r, U r * (U r)ᴴ = 1) : (paddedMix s p U).trace = 1 := by
  simp [paddedMix, Matrix.trace_sum, Matrix.trace_smul, paddedUnitaryOutput_trace _ _ (hU _),
    Complex.real_smul, ← Complex.ofReal_sum, htotal]

theorem mix_sector_probability {R : Type*} [Fintype R] (s : β)
    (p : R → ℝ) (U : R → Matrix (Index × β) (Index × β) ℂ)
    (hU : ∀ r, U r * (U r)ᴴ = 1) (k : Sector) :
    born (effect s k) (paddedMix s p U) =
      ∑ r, p r * recoveredSector (fun i => U r (i, s) (i, s)) k := by
  simp only [born, paddedMix, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  apply Finset.sum_congr rfl
  intro r _
  rw [← born, unitary_sector_probability s (U r) (hU r)]

private theorem sum_effect_positive (s : β) (I : Finset Sector) :
    (∑ k ∈ I, effect s k).PosSemidef := by
  induction I using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : PaddedChoi β).PosSemidef)
  | insert k I hk ih => simpa [Finset.sum_insert hk] using (effect_positive s k).add ih

/-- The same eight effects contract trace norm on the full output space. -/
theorem sector_l1_le_nuclearNorm (s : β) (ρ τ : PaddedChoi β) (hρ : ρ.PosSemidef)
    (hτ : τ.PosSemidef) (tρ : ρ.trace = 1) (tτ : τ.trace = 1) :
    ∑ k, |born (effect s k) ρ - born (effect s k) τ| ≤ nuclearNorm (ρ - τ) := by
  classical
  let Δ := fun k => born (effect s k) (ρ - τ)
  let I := Finset.univ.filter fun k => 0 ≤ Δ k
  let J := Finset.univ.filter fun k => ¬ 0 ≤ Δ k
  let E := ∑ k ∈ I, effect s k
  have hpartition (f : Sector → ℝ) :
      (∑ k ∈ I, f k) + ∑ k ∈ J, f k = ∑ k, f k :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hE : IsEffect E := by
    refine ⟨sum_effect_positive s I, ?_⟩
    have hc : 1 - E = ∑ k ∈ J, effect s k := by
      have h : (∑ k ∈ I, effect s k) + ∑ k ∈ J, effect s k = ∑ k, effect s k :=
        Finset.sum_filter_add_sum_filter_not _ _ _
      rw [effect_complete] at h
      exact sub_eq_of_eq_add' h.symm
    rw [hc]
    exact sum_effect_positive s J
  have hb (K : Finset Sector) :
      born (∑ k ∈ K, effect s k) (ρ - τ) = ∑ k ∈ K, Δ k := by
    simp [born, Δ, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have hz : ∑ k, Δ k = 0 := by
    rw [← hb Finset.univ, effect_complete]
    simp [born, Matrix.trace_sub, tρ, tτ]
  have ha : ∑ k, |Δ k| = 2 * born E (ρ - τ) := by
    rw [← hpartition (fun k => |Δ k|)]
    have hI : (∑ k ∈ I, |Δ k|) = ∑ k ∈ I, Δ k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [abs_of_nonneg (Finset.mem_filter.mp hk).2]
    have hJ : (∑ k ∈ J, |Δ k|) = -∑ k ∈ J, Δ k := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hk).2)]
    rw [hI, hJ]
    change _ = 2 * born (∑ k ∈ I, effect s k) (ρ - τ)
    rw [hb]
    linarith only [hpartition Δ, hz]
  have hgap := (density_outcomeGap_isGreatest hρ hτ tρ tτ).2
    (show outcomeGap E (ρ - τ) ∈ _ from ⟨E, hE, rfl⟩)
  change born E (ρ - τ) ≤ _ at hgap
  have hs (k : Sector) : born (effect s k) ρ - born (effect s k) τ = Δ k := by
    simp [born, Δ, Matrix.mul_sub, Matrix.trace_sub]
  simp_rw [hs]
  rw [ha]
  exact (by linarith only [hgap] : _ ≤ hermitianTraceNorm
    (hρ.isHermitian.sub hτ.isHermitian)).trans
      (hermitianTraceNorm_le_nuclearNorm (hρ.isHermitian.sub hτ.isHermitian))

/-- The compact active phase-law infimum gives the same lower bound for every
spectator dimension and every finite joint mixed-unitary competitor. -/
theorem phase_infimum_le_padded {R : Type*} [Fintype R] (a : ℝ)
    (ha : tetraSliceQ < a) (ha1 : a ≤ 1) (s : β) (D : Matrix β β ℂ) (hD : D s s = 1)
    (p : R → ℝ) (U : R → Matrix (Index × β) (Index × β) ℂ)
    (hp : ∀ r, 0 ≤ p r) (htotal : ∑ r, p r = 1) (hU : ∀ r, U r * (U r)ᴴ = 1) :
    sInf (ChannelCompact.sectorDistance (targetSector a) ''
      ChannelCompact.phaseMixtures sectorProjection) ≤
        nuclearNorm (paddedTarget a s D - paddedMix s p U) := by
  let v : ChannelCompact.Table := fun k => born (effect s k) (paddedMix s p U)
  have hv : v ∈ ChannelCompact.phaseMixtures sectorProjection := by
    have h : v = ∑ r, p r • recoveredSector (fun i => U r (i, s) (i, s)) := by
      funext k
      simpa only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        using mix_sector_probability s p U hU k
    rw [h]
    exact ChannelFinalBridge.mixed_recovered_mem p _ hp htotal
      (fun r i => unitary_diagonal_norm_le_one (U r) (hU r) (i, s))
  have hbdd : BddBelow (ChannelCompact.sectorDistance (targetSector a) ''
      ChannelCompact.phaseMixtures sectorProjection) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine (csInf_le hbdd ⟨v, hv, rfl⟩).trans ?_
  simpa only [ChannelCompact.sectorDistance, v, target_sector_probability a s D hD] using
    sector_l1_le_nuclearNorm s (paddedTarget a s D) (paddedMix s p U)
      (padded_target_positive a ha ha1 s D hD) (padded_mix_positive s p U hp)
      (padded_target_trace a ha ha1 s D hD) (padded_mix_trace s p U htotal hU)

theorem padded_uniform_strict {R : Type*} [Fintype R] (a : ℝ)
    (ha : tetraSliceQ < a) (ha1 : a ≤ 1) (s : β) (D : Matrix β β ℂ) (hD : D s s = 1)
    (p : R → ℝ) (U : R → Matrix (Index × β) (Index × β) ℂ)
    (hp : ∀ r, 0 ≤ p r) (htotal : ∑ r, p r = 1) (hU : ∀ r, U r * (U r)ᴴ = 1) :
    2 * (a - tetraSliceQ) < nuclearNorm (paddedTarget a s D - paddedMix s p U) := by
  obtain ⟨_, _, _, hstrict⟩ := ChannelCompact.tetrahedral_strict_phase_infimum a ha ha1
  exact hstrict.trans_le (phase_infimum_le_padded a ha ha1 s D hD p U hp htotal hU)

abbrev Spectators (k : ℕ) := Fin k → Fin 4

/-- Entrywise symbol of the k remaining copies in computational basis order. -/
noncomputable def spectatorSymbol (a : ℝ) (k : ℕ) : Matrix (Spectators k) (Spectators k) ℂ :=
  fun x y => ∏ i, radialSymbol (2 * a - 1) (x i) (y i)

theorem spectatorSymbol_diag (a : ℝ) (k : ℕ) (s : Spectators k) :
    spectatorSymbol a k s s = 1 := by
  simp [spectatorSymbol, radialSymbol, Matrix.smul_apply, Matrix.one_apply_eq, tetraH_diag]

/-- A normalized Choi witness for 3 + k copies, with one lower bound shared by
all k and by all competitors at a fixed parameter a. -/
theorem tensorPower_choi_lower {R : Type*} [Fintype R] (k : ℕ) (a : ℝ)
    (ha : tetraSliceQ < a) (ha1 : a ≤ 1)
    (p : R → ℝ) (U : R → Matrix (Index × Spectators k) (Index × Spectators k) ℂ)
    (hp : ∀ r, 0 ≤ p r) (htotal : ∑ r, p r = 1) (hU : ∀ r, U r * (U r)ᴴ = 1) :
    let s : Spectators k := fun _ => 0
    let lower := sInf (ChannelCompact.sectorDistance (targetSector a) ''
      ChannelCompact.phaseMixtures sectorProjection)
    nuclearNorm (paddedDensity s) = 1 ∧ 2 * (a - tetraSliceQ) < lower ∧
      lower ≤ nuclearNorm (paddedTarget a s (spectatorSymbol a k) - paddedMix s p U) := by
  dsimp only
  obtain ⟨_, _, _, hstrict⟩ := ChannelCompact.tetrahedral_strict_phase_infimum a ha ha1
  exact ⟨paddedDensity_nuclearNorm _, hstrict,
    phase_infimum_le_padded a ha ha1 _ _ (spectatorSymbol_diag a k _) p U hp htotal hU⟩

#print axioms paddedDensity_nuclearNorm
#print axioms unitary_sector_probability
#print axioms target_sector_probability
#print axioms phase_infimum_le_padded
#print axioms padded_uniform_strict
#print axioms tensorPower_choi_lower

end ChannelPadding
