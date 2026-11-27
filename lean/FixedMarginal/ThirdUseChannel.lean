import FixedMarginal.DiamondTheorem
import FixedMarginal.ThirdUseBound
import FixedMarginal.ThirdUseSharpMoment
import FixedMarginal.ThirdUseVariance

/-! From a product-frame root-sum bound to a physical 64-level Choi witness. -/

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace FixedMarginal

open TraceDual

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
/-- The sum-of-amplitudes estimate bounds the Gram quadratic on the closed
polydisc, so in particular it applies to arbitrary collective unitary diagonals. -/
theorem productFrame_polydisc_gram_le (W : Matrix α β ℂ) (b : ℝ)
    (hframe : ∀ ψ : β → ℂ, (∑ j, Complex.normSq (ψ j)) = 1 →
      (∑ i, ‖(W *ᵥ ψ) i‖) ≤ b)
    (z : α → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    (star z ⬝ᵥ (W * Wᴴ) *ᵥ z).re ≤ b ^ 2 := by
  have h := gram_quadratic_eq Wᴴ z
  rw [Matrix.conjTranspose_conjTranspose] at h
  rw [h]
  simpa only [Complex.sq_norm] using adjoint_polydisc_normSq_le W z b hz hframe

/-- Correlate each system basis vector with the corresponding ancilla basis vector. -/
def thirdUseEmbedding : Matrix (α × α) α ℂ :=
  fun x i => if x = (i, i) then 1 else 0

private theorem embedding_isometry :
    (thirdUseEmbedding : Matrix (α × α) α ℂ)ᴴ *
      (thirdUseEmbedding : Matrix (α × α) α ℂ) = (1 : Matrix α α ℂ) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, thirdUseEmbedding,
    Matrix.one_apply, Prod.mk.injEq, eq_comm]

noncomputable def thirdUseLift (M : Matrix α α ℂ) : Matrix (α × α) (α × α) ℂ :=
  thirdUseEmbedding * M * (thirdUseEmbedding : Matrix (α × α) α ℂ)ᴴ

private theorem lift_mul (M N : Matrix α α ℂ) :
    thirdUseLift M * thirdUseLift N = thirdUseLift (M * N) := by
  unfold thirdUseLift
  calc
    _ = thirdUseEmbedding * (M * ((thirdUseEmbedding : Matrix (α × α) α ℂ)ᴴ *
          thirdUseEmbedding) * N) * thirdUseEmbeddingᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [embedding_isometry, Matrix.mul_one]

private theorem lift_trace (M : Matrix α α ℂ) : (thirdUseLift M).trace = M.trace := by
  rw [thirdUseLift, Matrix.trace_mul_comm, ← Matrix.mul_assoc, embedding_isometry, Matrix.one_mul]

private theorem lift_apply (M : Matrix α α ℂ) (x y : α × α) :
    thirdUseLift M x y = if x.1 = x.2 ∧ y.1 = y.2 then M x.1 y.1 else 0 := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  by_cases hab : a = b <;> by_cases hcd : c = d
  · subst b
    subst d
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · have hy (i : α) : ¬ (c = i ∧ d = i) := fun h => hcd (h.1.trans h.2.symm)
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, hy, hcd]
  · have hx (i : α) : ¬ (a = i ∧ b = i) := fun h => hab (h.1.trans h.2.symm)
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, hx, hab]
  · have hy (i : α) : ¬ (c = i ∧ d = i) := fun h => hcd (h.1.trans h.2.symm)
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, hy, hab]

/-- The normalized maximally entangled vector on a 64-level system. -/
noncomputable def thirdUseInput : α × α → ℂ := fun x => if x.1 = x.2 then 1 / 8 else 0

noncomputable def thirdUseDensity : Matrix (α × α) (α × α) ℂ :=
  vecMulVec (thirdUseInput : α × α → ℂ) (star thirdUseInput)

theorem thirdUseDensity_positive :
    (thirdUseDensity : Matrix (α × α) (α × α) ℂ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

private theorem input_unit (hcard : Fintype.card α = 64) :
    star (thirdUseInput : α × α → ℂ) ⬝ᵥ thirdUseInput = 1 := by
  simp [dotProduct, Pi.star_apply, thirdUseInput, Fintype.sum_prod_type, hcard]
  rw [map_ofNat]
  norm_num

theorem thirdUseDensity_nuclearNorm (hcard : Fintype.card α = 64) :
    nuclearNorm (thirdUseDensity : Matrix (α × α) (α × α) ℂ) = 1 :=
  pureDensity_nuclearNorm_eq_one _ (input_unit hcard)

theorem thirdUseDensity_trace (hcard : Fintype.card α = 64) :
    (thirdUseDensity : Matrix (α × α) (α × α) ℂ).trace = 1 := by
  rw [thirdUseDensity, trace_vecMulVec, dotProduct_comm, input_unit hcard]

noncomputable def thirdUseUnitaryOutput (U : Matrix α α ℂ) :
    Matrix (α × α) (α × α) ℂ :=
  (U ⊗ₖ (1 : Matrix α α ℂ)) * thirdUseDensity * (U ⊗ₖ (1 : Matrix α α ℂ))ᴴ

private theorem unitary_trace (hcard : Fintype.card α = 64)
    (U : Matrix α α ℂ) (hU : U * Uᴴ = 1) : (thirdUseUnitaryOutput U).trace = 1 := by
  let V := U ⊗ₖ (1 : Matrix α α ℂ)
  have hV : Vᴴ * V = 1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_eq_one_comm.mp hU, Matrix.one_mul]
    exact Matrix.one_kronecker_one
  change (V * thirdUseDensity * Vᴴ).trace = 1
  rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul, thirdUseDensity_trace hcard]

private theorem lift_isProjection (P : Matrix α α ℂ) (hP : Pᴴ = P) (hPP : P * P = P) :
    (thirdUseLift P).IsHermitian ∧ thirdUseLift P * thirdUseLift P = thirdUseLift P := by
  constructor
  · change (thirdUseLift P)ᴴ = thirdUseLift P
    simp [thirdUseLift, Matrix.conjTranspose_mul, Matrix.mul_assoc, hP]
  · rw [lift_mul, hPP]

/-- The lifted projection and its complement are both physical effects. -/
theorem thirdUseLift_isEffect (P : Matrix α α ℂ) (hP : Pᴴ = P) (hPP : P * P = P) :
    IsEffect (thirdUseLift P) := by
  obtain ⟨hE, hEE⟩ := lift_isProjection P hP hPP
  constructor
  · simpa only [hE.eq, hEE] using Matrix.posSemidef_self_mul_conjTranspose (thirdUseLift P)
  · have hQ : (1 - thirdUseLift P)ᴴ = 1 - thirdUseLift P := by simp [hE.eq]
    have hQQ : (1 - thirdUseLift P) * (1 - thirdUseLift P) = 1 - thirdUseLift P := by
      simp [Matrix.sub_mul, Matrix.mul_sub, hEE]
    have h := Matrix.posSemidef_self_mul_conjTranspose (1 - thirdUseLift P)
    rwa [hQ, hQQ] at h

private theorem input_unitary_vector (U : Matrix α α ℂ) (x : α × α) :
    ((U ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ thirdUseInput) x = U x.1 x.2 / 8 := by
  rcases x with ⟨a, b⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [thirdUseInput, Matrix.one_apply, div_eq_mul_inv]

private theorem unitary_witness (P U : Matrix α α ℂ) :
    let d := fun i => U i i
    ((thirdUseLift P * thirdUseUnitaryOutput U).trace).re = (star d ⬝ᵥ P *ᵥ d).re / 64 := by
  dsimp only
  let V := U ⊗ₖ (1 : Matrix α α ℂ)
  let ψ := V *ᵥ thirdUseInput
  have hcompress : (thirdUseEmbedding : Matrix (α × α) α ℂ)ᴴ *ᵥ ψ =
      (1 / 8 : ℂ) • (fun i => U i i) := by
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, thirdUseEmbedding, ψ, V,
      input_unitary_vector, Finset.sum_ite_eq', div_eq_mul_inv, mul_comm]
  have houtput : thirdUseUnitaryOutput U = vecMulVec ψ (star ψ) := by
    change V * vecMulVec thirdUseInput (star thirdUseInput) * Vᴴ = _
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  rw [houtput, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [thirdUseLift, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hstar := Matrix.star_mulVec (thirdUseEmbedding : Matrix (α × α) α ℂ)ᴴ ψ
  rw [Matrix.conjTranspose_conjTranspose] at hstar
  rw [← hstar, hcompress, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
  simp
  ring

private theorem target_output (P : Matrix α α ℂ) :
    schurWithAncilla ((8 : ℂ) • P) thirdUseDensity = thirdUseLift ((1 / 8 : ℂ) • P) := by
  ext x y
  rw [lift_apply]
  by_cases hx : x.1 = x.2 <;> by_cases hy : y.1 = y.2 <;>
    simp [schurWithAncilla, thirdUseDensity, thirdUseInput, hx, hy, Matrix.vecMulVec_apply,
      star_ofNat]
  ring

/-- A 64-row isometric frame with constant projection diagonal one eighth
and a uniform normalized-vector amplitude bound gives a diamond lower witness
against every finite mixture of arbitrary collective unitaries. The target
symbol is eight times the frame projection. The bound uses the unhalved norm. -/
private theorem thirdUse_channel_lower_scaled (W : Matrix α β ℂ) (hcard : Fintype.card α = 64)
    (hW : Wᴴ * W = 1) (hd : ∀ i, (W * Wᴴ) i i = 1 / 8)
    (q a : ℝ) (hq : 0 ≤ q)
    (hframe : ∀ ψ : β → ℂ, (∑ j, Complex.normSq (ψ j)) = 1 →
      (∑ i, ‖(W *ᵥ ψ) i‖) ≤ 8 * Real.sqrt q * a)
    {ι : Type*} [Fintype ι] (p : ι → ℝ) (U : ι → Matrix α α ℂ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) (hU : ∀ j, U j * (U j)ᴴ = 1) :
    let P := W * Wᴴ
    2 * (1 - q * a ^ 2) ≤ nuclearNorm
      (schurWithAncilla ((8 : ℂ) • P) thirdUseDensity -
        ∑ j, (p j : ℂ) • thirdUseUnitaryOutput (U j)) := by
  dsimp only
  let P := W * Wᴴ
  let E := thirdUseLift P
  let X := schurWithAncilla ((8 : ℂ) • P) thirdUseDensity -
        ∑ j, (p j : ℂ) • thirdUseUnitaryOutput (U j)
  change _ ≤ nuclearNorm X
  have hP : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hPP : P * P = P := by
    change (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ
    calc
      _ = W * (Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.mul_one]
  obtain ⟨hE, hEE⟩ := lift_isProjection P hP hPP
  have hPtr : P.trace = 8 := by
    simp [Matrix.trace, P, hd, hcard]
    norm_num
  have htarget_trace :
      (schurWithAncilla ((8 : ℂ) • P) thirdUseDensity).trace = 1 := by
    rw [target_output, lift_trace, Matrix.trace_smul, hPtr]
    norm_num
  have htarget :
      (E * schurWithAncilla ((8 : ℂ) • P) thirdUseDensity).trace.re = 1 := by
    change (thirdUseLift P * _).trace.re = _
    rw [target_output, lift_mul, lift_trace, Matrix.mul_smul, hPP, Matrix.trace_smul, hPtr]
    norm_num
  have htrace : X.trace = 0 := by
    simp [X, Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul, htarget_trace,
      unitary_trace hcard _ (hU _), ← Complex.ofReal_sum, hs]
  have hunitary (j : ι) :
      (E * thirdUseUnitaryOutput (U j)).trace.re ≤ q * a ^ 2 := by
    change (thirdUseLift P * thirdUseUnitaryOutput (U j)).trace.re ≤ _
    rw [unitary_witness]
    have h := productFrame_polydisc_gram_le W _ hframe (fun i => U j i i)
      (unitary_diagonal_norm_le_one _ (hU j))
    rw [mul_pow, mul_pow, Real.sq_sqrt hq] at h
    linarith only [h]
  have hmix :
      (∑ j, p j * (E * thirdUseUnitaryOutput (U j)).trace.re) ≤
        q * a ^ 2 := by
    calc
      _ ≤ ∑ j, p j * (q * a ^ 2) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hunitary j) (hp j))
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  have hw := traceNuclear_binary_witness E X hE hEE htrace
  have hgap : (E * X).trace.re =
      1 - ∑ j, p j * (E * thirdUseUnitaryOutput (U j)).trace.re := by
    simp only [X, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul, Complex.sub_re, Complex.re_sum,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [htarget]
  rw [hgap] at hw
  linarith only [hw, hmix]

/-- The original Hellinger constant gives the same witness without the sharper
marginal optimization. -/
theorem thirdUse_channel_lower (W : Matrix α β ℂ) (hcard : Fintype.card α = 64)
    (hW : Wᴴ * W = 1) (hd : ∀ i, (W * Wᴴ) i i = 1 / 8)
    (q : ℝ) (hq : 0 ≤ q)
    (hframe : ∀ ψ : β → ℂ, (∑ j, Complex.normSq (ψ j)) = 1 →
      (∑ i, ‖(W *ᵥ ψ) i‖) ≤ 8 * Real.sqrt q * (161 / 162 : ℝ))
    {ι : Type*} [Fintype ι] (p : ι → ℝ) (U : ι → Matrix α α ℂ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) (hU : ∀ j, U j * (U j)ᴴ = 1) :
    let P := W * Wᴴ
    2 * (1 - q * (161 / 162 : ℝ) ^ 2) ≤ nuclearNorm
      (schurWithAncilla ((8 : ℂ) • P) thirdUseDensity -
        ∑ j, (p j : ℂ) • thirdUseUnitaryOutput (U j)) :=
  thirdUse_channel_lower_scaled W hcard hW hd q (161 / 162) hq hframe p U hp hs hU

abbrev ThirdUseSystem := (Fin 4 × Fin 4) × Fin 4
abbrev ThirdUseLatent := (Fin 2 × Fin 2) × Fin 2

noncomputable def thirdUseFrame : Matrix ThirdUseSystem ThirdUseLatent ℂ :=
  (tetraW ⊗ₖ tetraW) ⊗ₖ tetraW

theorem thirdUseFrame_isometry : thirdUseFrameᴴ * thirdUseFrame = 1 := by
  simp only [thirdUseFrame, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    tetraW_conjTranspose_mul, Matrix.one_kronecker_one]

theorem thirdUseFrame_projection :
    thirdUseFrame * thirdUseFrameᴴ = (tetraP ⊗ₖ tetraP) ⊗ₖ tetraP := by
  simp only [thirdUseFrame, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    tetraW_gram]

theorem thirdUseFrame_diagonal (i : ThirdUseSystem) :
    (thirdUseFrame * thirdUseFrameᴴ) i i = 1 / 8 := by
  rw [thirdUseFrame_projection]
  simp only [Matrix.kroneckerMap_apply, tetraP_diag]
  norm_num

theorem thirdUseFrame_channel_symbol :
    (8 : ℂ) • (thirdUseFrame * thirdUseFrameᴴ) = (tetraGram ⊗ₖ tetraGram) ⊗ₖ tetraGram := by
  rw [thirdUseFrame_projection, tetraGram_eq_two_smul_tetraP]
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem isometric_normSq_sum {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (W : Matrix r c ℂ) (hW : Wᴴ * W = 1) (v : c → ℂ) :
    (∑ i, Complex.normSq ((W *ᵥ v) i)) = ∑ i, Complex.normSq (v i) := by
  have h := gram_quadratic_eq W v
  rw [hW, Matrix.one_mulVec] at h
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h
  simpa only [Complex.sq_norm] using h.symm

/-- The unnormalized qubit left after fixing the first two SIC outcomes. -/
noncomputable def thirdUseRemaining (ψ : ThirdUseLatent → ℂ) (i : Fin 4 × Fin 4) (b : Fin 2) : ℂ :=
  ∑ a : Fin 2 × Fin 2, (tetraW ⊗ₖ tetraW) i a * ψ (a, b)

private theorem remaining_frame_apply (ψ : ThirdUseLatent → ℂ)
    (i : Fin 4 × Fin 4) (j : Fin 4) :
    (thirdUseFrame *ᵥ ψ) (i, j) = (tetraW *ᵥ thirdUseRemaining ψ i) j := by
  simp only [thirdUseFrame, thirdUseRemaining, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_left_comm]
  ring

noncomputable def thirdUsePopulation (ψ : ThirdUseLatent → ℂ)
    (i : Fin 4 × Fin 4) (j : Fin 4) : ℝ :=
  Complex.normSq ((thirdUseFrame *ᵥ ψ) (i, j))

theorem thirdUsePopulation_rowSum (ψ : ThirdUseLatent → ℂ) (i : Fin 4 × Fin 4) :
    (∑ j, thirdUsePopulation ψ i j) = ∑ b, Complex.normSq (thirdUseRemaining ψ i b) := by
  simp only [thirdUsePopulation, remaining_frame_apply]
  exact isometric_normSq_sum tetraW tetraW_conjTranspose_mul _

private theorem remaining_conditional_affinity (ψ : ThirdUseLatent → ℂ) (i : Fin 4 × Fin 4)
    (hi : 0 < ∑ j, thirdUsePopulation ψ i j) :
    (1 / 2 : ℝ) * (∑ j, Real.sqrt
        (thirdUsePopulation ψ i j / (∑ l, thirdUsePopulation ψ i l))) ≤
      Real.sqrt ((2 + Real.sqrt 3) / 4) := by
  let mass := ∑ j, thirdUsePopulation ψ i j
  let r := Real.sqrt mass
  have hr : 0 < r := Real.sqrt_pos.2 hi
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hn : Complex.normSq (r : ℂ) = mass := by
    rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hi.le]
  let v (b : Fin 2) := thirdUseRemaining ψ i b / (r : ℂ)
  have hv : (∑ b, Complex.normSq (v b)) = 1 := by
    simp only [v, Complex.normSq_div, hn]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← thirdUsePopulation_rowSum, ← div_eq_mul_inv]
    exact div_self (ne_of_gt hi)
  have heq (j : Fin 4) : Complex.normSq ((tetraW *ᵥ v) j) =
      thirdUsePopulation ψ i j / mass := by
    have he : v = ((r : ℂ)⁻¹ : ℂ) • thirdUseRemaining ψ i := by
      funext b
      simp [v, div_eq_mul_inv, mul_comm]
    rw [he, Matrix.mulVec_smul]
    simp [thirdUsePopulation, remaining_frame_apply, hn, div_eq_mul_inv,
      mul_comm]
  have hb := tetrahedral_sqrt_sum_le _ _ _ _
    ⟨Complex.normSq_nonneg _, tetraPopulation_le_half v hv 0⟩
    ⟨Complex.normSq_nonneg _, tetraPopulation_le_half v hv 1⟩
    ⟨Complex.normSq_nonneg _, tetraPopulation_le_half v hv 2⟩
    ⟨Complex.normSq_nonneg _, tetraPopulation_le_half v hv 3⟩
    (by simpa only [Fin.sum_univ_four] using tetraPopulation_sum v hv)
    (by simpa only [Fin.sum_univ_four] using tetraPopulation_sum_sq v hv)
  have hsqrt : Real.sqrt ((2 + Real.sqrt 3) / 4) =
      Real.sqrt (2 + Real.sqrt 3) / 2 := by
    rw [Real.sqrt_div (by positivity : 0 ≤ 2 + Real.sqrt 3)]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_nonneg (4 : ℝ)]
    rw [h4]
  change (1 / 2 : ℝ) * (∑ j, Real.sqrt (thirdUsePopulation ψ i j / mass)) ≤ _
  rw [hsqrt]
  simp_rw [← heq]
  rw [Fin.sum_univ_four]
  linarith only [hb]

theorem thirdUsePopulation_rowCap (ψ : ThirdUseLatent → ℂ)
    (hψ : (∑ j, Complex.normSq (ψ j)) = 1) (i : Fin 4 × Fin 4) :
    (∑ j, thirdUsePopulation ψ i j) ≤ 1 / 4 := by
  have ht (j : Fin 4) : (∑ a, ‖tetraW j a‖ ^ 2) = (1 / 2 : ℝ) := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => (M j j).re) tetraW_gram
    change ((tetraW * tetraWᴴ) j j).re = (tetraP j j).re at h
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, tetraP_diag, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.div_re] using h
  let f : Fin 2 × Fin 2 → ℝ := fun a => ‖(tetraW ⊗ₖ tetraW) i a‖
  have hf : (∑ a, f a ^ 2) = 1 / 4 := by
    simp only [f, Matrix.kroneckerMap_apply, norm_mul, mul_pow, Fintype.sum_prod_type,
      ← Finset.mul_sum, ht]
    rw [← Finset.sum_mul, ht]
    norm_num
  rw [thirdUsePopulation_rowSum]
  have hbound (b : Fin 2) :
      Complex.normSq (thirdUseRemaining ψ i b) ≤
        (1 / 4 : ℝ) * (∑ a : Fin 2 × Fin 2, ‖ψ (a, b)‖ ^ 2) := by
    have htriangle : ‖thirdUseRemaining ψ i b‖ ≤ ∑ a, f a * ‖ψ (a, b)‖ := by
      simpa only [thirdUseRemaining, norm_mul, f] using
        norm_sum_le Finset.univ (fun a : Fin 2 × Fin 2 => (tetraW ⊗ₖ tetraW) i a * ψ (a, b))
    rw [Complex.normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) htriangle 2).trans (by
      simpa only [hf] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f
        (fun a : Fin 2 × Fin 2 => ‖ψ (a, b)‖))
  calc
    _ ≤ ∑ b, (1 / 4 : ℝ) * (∑ a : Fin 2 × Fin 2, ‖ψ (a, b)‖ ^ 2) :=
      Finset.sum_le_sum (fun b _ => hbound b)
    _ = 1 / 4 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Complex.sq_norm]
      rw [← Fintype.sum_prod_type (fun a : ThirdUseLatent => Complex.normSq (ψ a)), hψ, mul_one]

/-- Given the variance for the product-SIC marginal, normalization,
the conditional SIC estimate, and the three-use amplitude estimate follow. -/
private theorem thirdUseFrame_l1_of_table_bound (ψ : ThirdUseLatent → ℂ)
    (hψ : (∑ j, Complex.normSq (ψ j)) = 1)
    (c : ℝ) (hc : 0 ≤ c)
    (hTable : ∀ a : Fin 16 → Fin 4 → ℝ,
      (∀ i j, 0 ≤ a i j) → (∀ i, (∑ j, a i j) ≤ 1 / 4) →
      (∑ i, ∑ j, a i j) = 1 →
      (1 / 144 ≤ ∑ i, ((∑ j, a i j) - 1 / 16) ^ 2) →
      (∀ i, 0 < (∑ j, a i j) →
        (1 / 2 : ℝ) * (∑ j, Real.sqrt (a i j / (∑ l, a i l))) ≤
          Real.sqrt ((2 + Real.sqrt 3) / 4)) →
      ((1 / 8 : ℝ) * ∑ i, ∑ j, Real.sqrt (a i j)) ^ 2 ≤
        (2 + Real.sqrt 3) / 4 * c ^ 2)
    (hvariance : 1 / 144 ≤ ∑ i, ((∑ j, thirdUsePopulation ψ i j) - 1 / 16) ^ 2) :
    (∑ i, ‖(thirdUseFrame *ᵥ ψ) i‖) ≤
      8 * Real.sqrt ((2 + Real.sqrt 3) / 4) * c := by
  let e : Fin 16 ≃ Fin 4 × Fin 4 :=
    (finCongr (by norm_num [Fintype.card_prod])).trans (Fintype.equivFin _).symm
  let a : Fin 16 → Fin 4 → ℝ := fun i j => thirdUsePopulation ψ (e i) j
  have hmass : (∑ i, ∑ j, a i j) = 1 := by
    dsimp only [a]
    rw [Equiv.sum_comp e (fun i => ∑ j, thirdUsePopulation ψ i j)]
    simp only [thirdUsePopulation]
    rw [← Fintype.sum_prod_type (fun i : ThirdUseSystem => Complex.normSq ((thirdUseFrame *ᵥ ψ) i))]
    rw [isometric_normSq_sum thirdUseFrame thirdUseFrame_isometry ψ, hψ]
  have hvar : 1 / 144 ≤ ∑ i, ((∑ j, a i j) - 1 / 16) ^ 2 := by
    dsimp only [a]
    rwa [Equiv.sum_comp e (fun i => ((∑ j, thirdUsePopulation ψ i j) - 1 / 16) ^ 2)]
  let q : ℝ := (2 + Real.sqrt 3) / 4
  have hq : 0 ≤ q := by positivity
  have h := hTable a
    (fun _ _ => Complex.normSq_nonneg _) (fun i => thirdUsePopulation_rowCap ψ hψ (e i)) hmass hvar
    (fun i => remaining_conditional_affinity ψ (e i))
  dsimp only [a] at h
  rw [Equiv.sum_comp e (fun i => ∑ j, Real.sqrt (thirdUsePopulation ψ i j))] at h
  simp only [thirdUsePopulation, ← Complex.norm_def] at h
  rw [← Fintype.sum_prod_type (fun i : ThirdUseSystem => ‖(thirdUseFrame *ᵥ ψ) i‖)] at h
  have hb : (8 * Real.sqrt q * c) ^ 2 =
      64 * (q * c ^ 2) := by rw [mul_pow, mul_pow, Real.sq_sqrt hq]; ring
  have hL : 0 ≤ ∑ i, ‖(thirdUseFrame *ᵥ ψ) i‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hB : 0 ≤ 8 * Real.sqrt q * c := by positivity
  change _ ≤ 8 * Real.sqrt q * c
  apply (sq_le_sq₀ hL hB).mp
  change _ ≤ q * c ^ 2 at h
  nlinarith only [h, hb]

/-- Propagate the original Hellinger estimate through the conditional outcomes. -/
theorem thirdUseFrame_l1_of_marginal (ψ : ThirdUseLatent → ℂ)
    (hψ : (∑ j, Complex.normSq (ψ j)) = 1)
    (hvariance : 1 / 144 ≤ ∑ i, ((∑ j, thirdUsePopulation ψ i j) - 1 / 16) ^ 2) :
    (∑ i, ‖(thirdUseFrame *ᵥ ψ) i‖) ≤
      8 * Real.sqrt ((2 + Real.sqrt 3) / 4) * (161 / 162 : ℝ) :=
  thirdUseFrame_l1_of_table_bound ψ hψ (161 / 162) (by norm_num)
    (fun a ha hcap hm hv hr =>
      thirdUse_probability_table_affinity_le a ((2 + Real.sqrt 3) / 4)
        (by positivity) ha hcap hm hv hr) hvariance

/-- Specialize the lower witness to the actual tensor-product tetrahedral
channel. The input still needed is a uniform bound on pure-frame amplitudes. -/
theorem tetrahedral_thirdUse_channel_lower
    (hframe : ∀ ψ : ThirdUseLatent → ℂ, (∑ j, Complex.normSq (ψ j)) = 1 →
      (∑ i, ‖(thirdUseFrame *ᵥ ψ) i‖) ≤
        8 * Real.sqrt ((2 + Real.sqrt 3) / 4) * (161 / 162 : ℝ))
    {ι : Type*} [Fintype ι] (p : ι → ℝ) (U : ι → Matrix ThirdUseSystem ThirdUseSystem ℂ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) (hU : ∀ j, U j * (U j)ᴴ = 1) :
    2 * (1 - (2 + Real.sqrt 3) / 4 * (161 / 162 : ℝ) ^ 2) ≤ nuclearNorm
      (schurWithAncilla ((tetraGram ⊗ₖ tetraGram) ⊗ₖ tetraGram) thirdUseDensity -
        ∑ j, (p j : ℂ) • thirdUseUnitaryOutput (U j)) := by
  have h := thirdUse_channel_lower thirdUseFrame
    (by norm_num [ThirdUseSystem, Fintype.card_prod]) thirdUseFrame_isometry
    thirdUseFrame_diagonal ((2 + Real.sqrt 3) / 4) (by positivity) hframe p U hp hs hU
  dsimp only at h
  rwa [thirdUseFrame_channel_symbol] at h

private theorem frame_marginal_variance (ψ : ThirdUseLatent → ℂ)
    (hψ : (∑ j, Complex.normSq (ψ j)) = 1) :
    1 / 144 ≤ ∑ i, ((∑ j, thirdUsePopulation ψ i j) - 1 / 16) ^ 2 := by
  let V : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := fun a b => ψ (a,b)
  have htrace : (coefficientMarginal V).trace = 1 := by
    rw [coefficientMarginal_trace]
    change Complex.ofReal (∑ a : Fin 2 × Fin 2, ∑ b : Fin 2, Complex.normSq (ψ (a,b))) = 1
    rw [← Fintype.sum_prod_type (fun i : ThirdUseLatent => Complex.normSq (ψ i)), hψ]
    norm_num
  have hrow (i : Fin 4 × Fin 4) :
      (∑ j, thirdUsePopulation ψ i j) = (productSicResponse (coefficientMarginal V) i).re := by
    rw [thirdUsePopulation_rowSum, productSicResponse_coefficientMarginal]
    rfl
  simpa only [hrow] using productSic_gram_variance V htrace

/-- The physical product SIC supplies the variance required by the three-use
amplitude estimate for every normalized pure three-qubit input. -/
theorem thirdUseFrame_l1_bound (ψ : ThirdUseLatent → ℂ)
    (hψ : (∑ j, Complex.normSq (ψ j)) = 1) :
    (∑ i, ‖(thirdUseFrame *ᵥ ψ) i‖) ≤
      8 * Real.sqrt ((2 + Real.sqrt 3) / 4) * (161 / 162 : ℝ) :=
  thirdUseFrame_l1_of_marginal ψ hψ (frame_marginal_variance ψ hψ)

/-- The sharp scalar marginal estimate applied to every physical product-SIC
input. It is an upper bound on the physical amplitude, with no assertion
that the scalar extremizer is a realizable SIC marginal. -/
theorem thirdUseFrame_sharp_l1_bound (ψ : ThirdUseLatent → ℂ)
    (hψ : (∑ j, Complex.normSq (ψ j)) = 1) :
    (∑ i, ‖(thirdUseFrame *ᵥ ψ) i‖) ≤
      8 * Real.sqrt ((2 + Real.sqrt 3) / 4) * thirdUseSharpAffinity :=
  thirdUseFrame_l1_of_table_bound ψ hψ thirdUseSharpAffinity thirdUseSharpAffinity_nonneg
    (fun a ha _ hm hv hr =>
      thirdUse_sharp_probability_table_affinity_le a ((2 + Real.sqrt 3) / 4)
        (by positivity) ha hm hv hr) (frame_marginal_variance ψ hψ)

/-- The quantitative noiseless three-use separation against all finite
mixtures of arbitrary 64-level unitaries, at one common normalized Choi input. -/
theorem tetrahedral_thirdUse_strict_lower
    {ι : Type*} [Fintype ι] (p : ι → ℝ) (U : ι → Matrix ThirdUseSystem ThirdUseSystem ℂ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) (hU : ∀ j, U j * (U j)ᴴ = 1) :
    let q : ℝ := (2 + Real.sqrt 3) / 4
    let X : Matrix (ThirdUseSystem × ThirdUseSystem) (ThirdUseSystem × ThirdUseSystem) ℂ :=
      thirdUseDensity
    let gap := nuclearNorm
      (schurWithAncilla ((tetraGram ⊗ₖ tetraGram) ⊗ₖ tetraGram) X -
        ∑ j, (p j : ℂ) • thirdUseUnitaryOutput (U j))
    nuclearNorm X = 1 ∧ 2 * (1 - q * (161 / 162 : ℝ) ^ 2) ≤ gap ∧ 2 * (1 - q) < gap := by
  dsimp only
  have h := tetrahedral_thirdUse_channel_lower thirdUseFrame_l1_bound p U hp hs hU
  exact ⟨thirdUseDensity_nuclearNorm (by norm_num [ThirdUseSystem, Fintype.card_prod]),
    h, (thirdUse_strictly_exceeds_twoUse _ (by positivity)).trans_le h⟩

/-- The improved scalar affinity is strictly smaller than the original
Hellinger estimate. -/
theorem thirdUseSharpAffinity_lt_previous : thirdUseSharpAffinity < 161 / 162 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 3)
  have hh : Real.sqrt (5 / 3 : ℝ) < 1294 / 1000 := by
    nlinarith [Real.sqrt_nonneg (5 / 3 : ℝ)]
  have hl : (128 / 100 : ℝ) < Real.sqrt (5 / 3) := by
    nlinarith [Real.sqrt_nonneg (5 / 3 : ℝ)]
  have hu : Real.sqrt thirdUseSharpHigh < 379 / 1000 := by
    apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 379 / 1000)).2
    unfold thirdUseSharpHigh
    linarith
  have hv : Real.sqrt thirdUseSharpLow < 2391 / 10000 := by
    apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2391 / 10000)).2
    unfold thirdUseSharpLow thirdUseSharpHigh
    linarith
  unfold thirdUseSharpAffinity
  linarith

/-- On the same normalized Choi input, the refined noiseless lower bound
strictly improves the previous bound for arbitrary finite 64-level unitary mixtures. -/
theorem tetrahedral_thirdUse_sharp_lower
    {ι : Type*} [Fintype ι] (p : ι → ℝ) (U : ι → Matrix ThirdUseSystem ThirdUseSystem ℂ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) (hU : ∀ j, U j * (U j)ᴴ = 1) :
    let q : ℝ := (2 + Real.sqrt 3) / 4
    let X : Matrix (ThirdUseSystem × ThirdUseSystem) (ThirdUseSystem × ThirdUseSystem) ℂ :=
      thirdUseDensity
    let gap := nuclearNorm
      (schurWithAncilla ((tetraGram ⊗ₖ tetraGram) ⊗ₖ tetraGram) X -
        ∑ j, (p j : ℂ) • thirdUseUnitaryOutput (U j))
    nuclearNorm X = 1 ∧ 2 * (1 - q * thirdUseSharpAffinity ^ 2) ≤ gap ∧
      2 * (1 - q * (161 / 162 : ℝ) ^ 2) < gap := by
  dsimp only
  let q : ℝ := (2 + Real.sqrt 3) / 4
  have hq : 0 < q := by positivity
  have h := thirdUse_channel_lower_scaled thirdUseFrame
    (by norm_num [ThirdUseSystem, Fintype.card_prod]) thirdUseFrame_isometry
    thirdUseFrame_diagonal q thirdUseSharpAffinity hq.le thirdUseFrame_sharp_l1_bound p U hp hs hU
  dsimp only at h
  rw [thirdUseFrame_channel_symbol] at h
  have hsquare : thirdUseSharpAffinity ^ 2 < (161 / 162 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ thirdUseSharpAffinity_lt_previous thirdUseSharpAffinity_nonneg (by decide)
  have hprod := mul_lt_mul_of_pos_left hsquare hq
  refine ⟨thirdUseDensity_nuclearNorm (by norm_num [ThirdUseSystem, Fintype.card_prod]), h, ?_⟩
  apply lt_of_lt_of_le ?_ h
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hprod 1) (by norm_num)

end FixedMarginal
