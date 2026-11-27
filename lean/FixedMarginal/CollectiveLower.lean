import FixedMarginal.DiamondTheorem

/-! A fixed-spectator lower witness against arbitrary collective unitaries. -/
namespace FixedMarginal

open Matrix TraceDual
open scoped Matrix Kronecker BigOperators ComplexOrder

abbrev TwoUseSystem := Fin 4 × Fin 4
abbrev TwoUseIndex := TwoUseSystem × Fin 4

/-- The embedding that fixes the spectator and correlates the first carrier with the ancilla. -/
def spectatorEmbedding (s : Fin 4) : Matrix TwoUseIndex (Fin 4) ℂ :=
  fun x i => if x = ((i, s), i) then 1 else 0

private theorem spectatorEmbedding_isometry (s : Fin 4) :
    (spectatorEmbedding s)ᴴ * spectatorEmbedding s = 1 := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, spectatorEmbedding,
    Matrix.one_apply, Prod.mk.injEq, eq_comm]

/-- Embed a system matrix into the fixed-spectator correlated-output subspace. -/
noncomputable def spectatorLift (s : Fin 4) (M : FourLevels) : Matrix TwoUseIndex TwoUseIndex ℂ :=
  spectatorEmbedding s * M * (spectatorEmbedding s)ᴴ

private theorem spectatorLift_mul (s : Fin 4) (M N : FourLevels) :
    spectatorLift s M * spectatorLift s N = spectatorLift s (M * N) := by
  unfold spectatorLift
  calc
    _ = spectatorEmbedding s * (M * ((spectatorEmbedding s)ᴴ * spectatorEmbedding s) * N) *
          (spectatorEmbedding s)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [spectatorEmbedding_isometry, Matrix.mul_one]

private theorem spectatorLift_trace (s : Fin 4) (M : FourLevels) :
    (spectatorLift s M).trace = M.trace := by
  rw [spectatorLift, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    spectatorEmbedding_isometry, Matrix.one_mul]

private theorem spectatorLift_hermitian (s : Fin 4) (M : FourLevels) (hM : Mᴴ = M) :
    (spectatorLift s M).IsHermitian := by
  change (spectatorLift s M)ᴴ = spectatorLift s M
  simp [spectatorLift, Matrix.conjTranspose_mul, Matrix.mul_assoc, hM]

private theorem spectatorLift_apply (s : Fin 4) (M : FourLevels) (x y : TwoUseIndex) :
    spectatorLift s M x y =
      if (x.1.2 = s ∧ x.1.1 = x.2) ∧ (y.1.2 = s ∧ y.1.1 = y.2)
      then M x.1.1 y.1.1 else 0 := by
  rcases x with ⟨⟨a, b⟩, c⟩
  rcases y with ⟨⟨d, e⟩, f⟩
  by_cases h₁ : b = s <;> by_cases h₂ : a = c <;>
    by_cases h₃ : e = s <;> by_cases h₄ : d = f <;>
    simp [spectatorLift, Matrix.mul_apply, Matrix.conjTranspose_apply, spectatorEmbedding,
      Prod.mk.injEq, h₁, h₂, h₃, h₄, eq_comm]
  all_goals
    first
    | have hfalse (x : Fin 4) : ¬ (a = x ∧ c = x) :=
        fun hx => h₂ (hx.1.trans hx.2.symm)
      simp [hfalse]
    | have hfalse (x : Fin 4) : ¬ (d = x ∧ f = x) :=
        fun hx => h₄ (hx.1.trans hx.2.symm)
      simp [hfalse]

/-- Preparing spectator s and a normalized maximally entangled state of the
first carrier and ancilla gives amplitude 1/2 on each |i,s,i⟩. -/
noncomputable def spectatorInput (s : Fin 4) : TwoUseIndex → ℂ :=
  fun x => if x.1.2 = s ∧ x.1.1 = x.2 then 1 / 2 else 0

noncomputable def spectatorInputDensity (s : Fin 4) : Matrix TwoUseIndex TwoUseIndex ℂ :=
  vecMulVec (spectatorInput s) (star (spectatorInput s))

private theorem spectatorInput_unit (s : Fin 4) : star (spectatorInput s) ⬝ᵥ spectatorInput s = 1 := by
  let w : Fin 4 → ℂ := fun _ => 1 / 2
  have hw : spectatorInput s = spectatorEmbedding s *ᵥ w := by
    funext x
    rcases x with ⟨⟨a, b⟩, c⟩
    by_cases hb : b = s <;> by_cases hc : a = c
    · subst b
      subst c
      simp [spectatorInput, spectatorEmbedding, Matrix.mulVec, dotProduct, Prod.mk.injEq,
        w]
    · have hf (i : Fin 4) : ¬ (a = i ∧ c = i) := fun h => hc (h.1.trans h.2.symm)
      simp [spectatorInput, spectatorEmbedding, Matrix.mulVec, dotProduct, Prod.mk.injEq,
        w, hb, hc, hf]
    · simp [spectatorInput, spectatorEmbedding, Matrix.mulVec, dotProduct, Prod.mk.injEq, w, hb]
    · simp [spectatorInput, spectatorEmbedding, Matrix.mulVec, dotProduct, Prod.mk.injEq, w, hb]
  rw [hw, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    spectatorEmbedding_isometry, Matrix.one_mulVec]
  norm_num [dotProduct, Pi.star_apply, w, star_div₀, star_ofNat, Fin.sum_univ_four]

theorem spectatorInput_nuclearNorm (s : Fin 4) : nuclearNorm (spectatorInputDensity s) = 1 :=
  pureDensity_nuclearNorm_eq_one _ (spectatorInput_unit s)

theorem spectatorInput_trace (s : Fin 4) : (spectatorInputDensity s).trace = 1 := by
  rw [spectatorInputDensity, trace_vecMulVec, dotProduct_comm, spectatorInput_unit]

/-- The output flag is a genuine projection, with a positive complementary effect. -/
theorem spectatorProjection (s : Fin 4) :
    let E := spectatorLift s tetraP
    E.IsHermitian ∧ E * E = E ∧ IsEffect E := by
  dsimp only
  have hp := spectatorLift_hermitian s tetraP tetraP_herm
  have hsq : spectatorLift s tetraP * spectatorLift s tetraP = spectatorLift s tetraP := by
    rw [spectatorLift_mul, tetraP_sq]
  refine ⟨hp, hsq, ?_, ?_⟩
  · simpa only [hp.eq, hsq] using
      Matrix.posSemidef_self_mul_conjTranspose (spectatorLift s tetraP)
  · have hc : (1 - spectatorLift s tetraP)ᴴ = 1 - spectatorLift s tetraP := by
      simp [hp.eq]
    have hc2 : (1 - spectatorLift s tetraP) * (1 - spectatorLift s tetraP) =
        1 - spectatorLift s tetraP := by
      simp [sub_mul, mul_sub, hsq]
    have h := Matrix.posSemidef_self_mul_conjTranspose (1 - spectatorLift s tetraP)
    rwa [hc, hc2] at h

/-- The target is the product of the same one-use Schur channel on both carriers. -/
noncomputable def spectatorProductOutput (t : ℝ) (s : Fin 4) : Matrix TwoUseIndex TwoUseIndex ℂ :=
  schurWithAncilla (radialSymbol t ⊗ₖ radialSymbol t) (spectatorInputDensity s)

private theorem spectatorProductOutput_eq (t : ℝ) (s : Fin 4) :
    spectatorProductOutput t s = spectatorLift s ((1 / 4 : ℂ) • radialSymbol t) := by
  have hdiag (i : Fin 4) : radialSymbol t i i = 1 := by simp [radialSymbol, tetraH_diag]
  ext x y
  rw [spectatorLift_apply]
  rcases x with ⟨⟨a, b⟩, c⟩
  rcases y with ⟨⟨d, e⟩, f⟩
  by_cases hx : b = s ∧ a = c <;> by_cases hy : e = s ∧ d = f <;>
    simp [spectatorProductOutput, schurWithAncilla, spectatorInputDensity, spectatorInput,
      hx, hy, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      hdiag]
  ring

private theorem spectatorProductOutput_trace (t : ℝ) (s : Fin 4) :
    (spectatorProductOutput t s).trace = 1 := by
  rw [spectatorProductOutput_eq, spectatorLift_trace]
  norm_num [Matrix.trace, Matrix.smul_apply, radialSymbol, tetraH_diag]

private theorem spectatorProduct_witness (t : ℝ) (s : Fin 4) :
    ((spectatorLift s tetraP * spectatorProductOutput t s).trace).re = (1 + t) / 2 := by
  rw [spectatorProductOutput_eq, spectatorLift_mul, spectatorLift_trace]
  have hrad : radialSymbol t =
      ((1 - ((1 - t : ℝ) : ℂ)) • tetraGram) + ((1 - t : ℝ) : ℂ) • 1 := by
    ext i j
    simp [radialSymbol, tetraGram, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have h := tetraSchurChoi_witness (1 - t)
  rw [← hrad, schurChoi, choiLift_mul, choiLift_trace] at h
  linarith

/-- An arbitrary collective 16-level unitary acts on both carriers but not the ancilla. -/
noncomputable def twoUseUnitaryAction (U : Matrix TwoUseSystem TwoUseSystem ℂ)
    (X : Matrix TwoUseIndex TwoUseIndex ℂ) : Matrix TwoUseIndex TwoUseIndex ℂ :=
  (U ⊗ₖ (1 : FourLevels)) * X * (U ⊗ₖ (1 : FourLevels))ᴴ

/-- Exact amplitude in the joint output before the spectator is checked. -/
theorem spectatorOutputVector_apply (s : Fin 4) (U : Matrix TwoUseSystem TwoUseSystem ℂ)
    (x : TwoUseIndex) :
    ((U ⊗ₖ (1 : FourLevels)) *ᵥ spectatorInput s) x =
      U x.1 (x.2, s) / 2 := by
  rcases x with ⟨⟨i, b⟩, k⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ((k, s), k)]
  · simp [spectatorInput, div_eq_mul_inv]
  · intro y _ hne
    rcases y with ⟨⟨a, b'⟩, c⟩
    by_cases hkc : k = c
    · by_cases hy : b' = s ∧ a = c
      · exact (hne (by simp [hy.1, hy.2, hkc])).elim
      · simp [spectatorInput, hy]
    · simp [hkc]
  · simp

/-- The flagged witness measures just the diagonal U[(i,s),(i,s)]/2.
The whole compressed block is allowed to be a strict contraction. -/
theorem spectatorCompression (s : Fin 4) (U : Matrix TwoUseSystem TwoUseSystem ℂ) :
    (spectatorEmbedding s)ᴴ *ᵥ ((U ⊗ₖ (1 : FourLevels)) *ᵥ spectatorInput s) =
      (1 / 2 : ℂ) • (fun i => U (i,s) (i,s)) := by
  funext i
  let ψ := (U ⊗ₖ (1 : FourLevels)) *ᵥ spectatorInput s
  change ((spectatorEmbedding s)ᴴ *ᵥ ψ) i = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ((i, s), i)]
  · simp [spectatorEmbedding, ψ, spectatorOutputVector_apply, div_eq_mul_inv, mul_comm]
  · intro y _ hy
    simp [Matrix.conjTranspose_apply, spectatorEmbedding, hy]
  · simp

private theorem twoUseUnitary_trace (s : Fin 4) (U : Matrix TwoUseSystem TwoUseSystem ℂ)
    (hU : U * Uᴴ = 1) : (twoUseUnitaryAction U (spectatorInputDensity s)).trace = 1 := by
  let V : Matrix TwoUseIndex TwoUseIndex ℂ := U ⊗ₖ (1 : FourLevels)
  have hV : Vᴴ * V = 1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_eq_one_comm.mp hU, Matrix.one_mul]
    exact Matrix.one_kronecker_one
  change (V * spectatorInputDensity s * Vᴴ).trace = 1
  rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul, spectatorInput_trace]

/-- The fixed output projection bounds the acceptance for every arbitrary
collective unitary by the original one-use flat-phase value. -/
theorem spectator_unitary_witness_bound (s : Fin 4)
    (U : Matrix TwoUseSystem TwoUseSystem ℂ) (hU : U * Uᴴ = 1) :
    ((spectatorLift s tetraP * twoUseUnitaryAction U (spectatorInputDensity s)).trace).re ≤
      (2 + Real.sqrt 3) / 4 := by
  let V : Matrix TwoUseIndex TwoUseIndex ℂ := U ⊗ₖ (1 : FourLevels)
  let ψ := V *ᵥ spectatorInput s
  have hout : twoUseUnitaryAction U (spectatorInputDensity s) = vecMulVec ψ (star ψ) := by
    change V * vecMulVec (spectatorInput s) (star (spectatorInput s)) * Vᴴ = _
    simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec, ψ]
  rw [hout, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [spectatorLift, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hstar := Matrix.star_mulVec (spectatorEmbedding s)ᴴ ψ
  rw [Matrix.conjTranspose_conjTranspose] at hstar
  rw [← hstar]
  have hcomp := spectatorCompression s U
  change (spectatorEmbedding s)ᴴ *ᵥ ψ = _ at hcomp
  rw [hcomp, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
  let d := fun i : Fin 4 => U (i,s) (i,s)
  have hquad : (star d ⬝ᵥ tetraP *ᵥ d).re ≤ 2 + Real.sqrt 3 := by
    have hgram := gram_quadratic_eq tetraWᴴ d
    rw [Matrix.conjTranspose_conjTranspose, tetraW_gram] at hgram
    rw [hgram]
    obtain ⟨w, hw, hbound⟩ := polydisc_le_phase tetraWᴴ.mulVecLin d
      (fun i => unitary_diagonal_norm_le_one U hU (i,s))
    exact hbound.trans (tetraW_flat_norm_sq_le w hw)
  simp
  change (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * (star d ⬝ᵥ tetraP *ᵥ d).re) ≤ _
  norm_num
  linarith

/-- The normalized fixed-spectator input gives the unhalved lower bound against
every finite mixture of arbitrary 16-level unitaries. This theorem imposes no
factorization of the rival and establishes only the lower bound. -/
theorem tetra_two_use_diamond_lower {ι : Type*} [Fintype ι] (t : ℝ) (s : Fin 4)
    (p : ι → ℝ) (U : ι → Matrix TwoUseSystem TwoUseSystem ℂ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hU : ∀ i, U i * (U i)ᴴ = 1) :
    nuclearNorm (spectatorInputDensity s) = 1 ∧
    radialGap t ≤ nuclearNorm (spectatorProductOutput t s -
      ∑ i, (p i : ℂ) • twoUseUnitaryAction (U i) (spectatorInputDensity s)) := by
  refine ⟨spectatorInput_nuclearNorm s, ?_⟩
  let Y := spectatorProductOutput t s -
    ∑ i, (p i : ℂ) • twoUseUnitaryAction (U i) (spectatorInputDensity s)
  let E := spectatorLift s tetraP
  have htr : Y.trace = 0 := by
    simp [Y, Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul,
      spectatorProductOutput_trace, twoUseUnitary_trace _ _ (hU _), ← Complex.ofReal_sum, hs]
  have hnorm := traceNuclear_binary_witness E Y (spectatorProjection s).1
    (spectatorProjection s).2.1 htr
  have hlinear : (E * Y).trace.re = (1 + t) / 2 -
      ∑ i, p i * (E * twoUseUnitaryAction (U i) (spectatorInputDensity s)).trace.re := by
    simp [Y, E, Matrix.mul_sub, Matrix.mul_sum, Matrix.trace_sub, Matrix.trace_sum,
      Matrix.trace_smul, Complex.mul_re, spectatorProduct_witness]
  have hcap :
      (∑ i, p i * (E * twoUseUnitaryAction (U i) (spectatorInputDensity s)).trace.re) ≤
      (2 + Real.sqrt 3) / 4 := by
    calc
      _ ≤ ∑ i, p i * ((2 + Real.sqrt 3) / 4) :=
        Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (spectator_unitary_witness_bound s (U i) (hU i)) (hp i))
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  rw [hlinear] at hnorm
  exact max_le (nuclearNorm_nonneg Y) (by linarith only [hcap, hnorm])

end FixedMarginal
