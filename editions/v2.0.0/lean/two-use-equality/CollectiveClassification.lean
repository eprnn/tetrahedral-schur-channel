import FixedMarginal.ThirdUseChannel
import FixedMarginal.PolydiscEquality
import FixedMarginal.UniquePhases

/-! Equality conditions for the two-use tetrahedral product witness. -/

open Matrix
open scoped BigOperators Matrix Kronecker ComplexConjugate

namespace FixedMarginal
namespace CollectiveClassification

noncomputable def sicBound : ℝ := Real.sqrt (2 + Real.sqrt 3)

private theorem sicBound_pos : 0 < sicBound := by unfold sicBound; positivity

private theorem sicBound_sq : sicBound ^ 2 = 2 + Real.sqrt 3 := by
  exact Real.sq_sqrt (by positivity)

noncomputable def productProjector : Matrix ProductSicIndex ProductSicIndex ℂ :=
  tetraP ⊗ₖ tetraP

private theorem productProjector_frame :
    productSicFrame * productSicFrameᴴ = productProjector := by
  change (tetraW ⊗ₖ tetraW) * (tetraW ⊗ₖ tetraW)ᴴ = _
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, tetraW_gram]
  rfl

noncomputable def conditionalVector (ψ : TwoQubitBasis → ℂ) (i : Fin 4) (b : Fin 2) : ℂ :=
  ∑ a, tetraW i a * ψ (a, b)

noncomputable def rowRadius (ψ : TwoQubitBasis → ℂ) (i : Fin 4) : ℝ :=
  Real.sqrt (∑ b, Complex.normSq (conditionalVector ψ i b))

noncomputable def rowAffinity (ψ : TwoQubitBasis → ℂ) (i : Fin 4) : ℝ :=
  ∑ j, ‖(productSicFrame *ᵥ ψ) (i, j)‖

private theorem conditional_output (ψ : TwoQubitBasis → ℂ) (i j : Fin 4) :
    (productSicFrame *ᵥ ψ) (i, j) = (tetraW *ᵥ conditionalVector ψ i) j := by
  simp only [productSicFrame, conditionalVector, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem frame_preserves_normSq (x : Fin 2 → ℂ) :
    (∑ i, Complex.normSq ((tetraW *ᵥ x) i)) = ∑ i, Complex.normSq (x i) := by
  have h := gram_quadratic_eq tetraW x
  rw [tetraW_conjTranspose_mul, Matrix.one_mulVec] at h
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h
  simpa only [Complex.sq_norm] using h.symm

private theorem rowRadius_nonneg (ψ : TwoQubitBasis → ℂ) (i : Fin 4) :
    0 ≤ rowRadius ψ i := Real.sqrt_nonneg _

private theorem rowRadius_sq (ψ : TwoQubitBasis → ℂ) (i : Fin 4) :
    rowRadius ψ i ^ 2 = ∑ b, Complex.normSq (conditionalVector ψ i b) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

private theorem rowRadius_sq_sum (ψ : TwoQubitBasis → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) : ∑ i, rowRadius ψ i ^ 2 = 1 := by
  simp_rw [rowRadius_sq]
  rw [← hψ, Fintype.sum_prod_type]
  calc
    _ = ∑ b, ∑ i, Complex.normSq (conditionalVector ψ i b) := Finset.sum_comm
    _ = ∑ b, ∑ a, Complex.normSq (ψ (a, b)) := by
      apply Finset.sum_congr rfl
      intro b _
      exact frame_preserves_normSq (fun a => ψ (a, b))
    _ = _ := Finset.sum_comm

private noncomputable def normalizedRow (ψ : TwoQubitBasis → ℂ) (i : Fin 4) : Fin 2 → ℂ :=
  ((rowRadius ψ i : ℂ)⁻¹ : ℂ) • conditionalVector ψ i

private theorem normalizedRow_norm (ψ : TwoQubitBasis → ℂ) (i : Fin 4)
    (hi : 0 < rowRadius ψ i) : ∑ b, Complex.normSq (normalizedRow ψ i b) = 1 := by
  simp only [normalizedRow, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
    Complex.normSq_inv, Complex.normSq_ofReal, ← pow_two, ← Finset.mul_sum, ← rowRadius_sq]
  exact inv_mul_cancel₀ (pow_ne_zero _ hi.ne')

private theorem conditionalVector_eq_normalizedRow (ψ : TwoQubitBasis → ℂ) (i : Fin 4)
    (hi : 0 < rowRadius ψ i) :
    conditionalVector ψ i = (rowRadius ψ i : ℂ) • normalizedRow ψ i := by
  have hc : (rowRadius ψ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi.ne'
  simp [normalizedRow, smul_smul, hc]

private theorem rowAffinity_eq (ψ : TwoQubitBasis → ℂ) (i : Fin 4)
    (hi : 0 < rowRadius ψ i) :
    rowAffinity ψ i = rowRadius ψ i * ∑ j, ‖(tetraW *ᵥ normalizedRow ψ i) j‖ := by
  simp only [rowAffinity, conditional_output]
  rw [conditionalVector_eq_normalizedRow ψ i hi]
  simp only [Matrix.mulVec_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hi.le, Finset.mul_sum]

private theorem tetraAffinity_le (x : Fin 2 → ℂ) (hx : ∑ b, Complex.normSq (x b) = 1) :
    (∑ j, ‖(tetraW *ᵥ x) j‖) ≤ sicBound := by
  have hp (j : Fin 4) : 0 ≤ tetraPopulation x j ∧ tetraPopulation x j ≤ 1 / 2 :=
    ⟨tetraPopulation_nonneg x j, tetraPopulation_le_half x hx j⟩
  have hs := tetraPopulation_sum x hx
  have hs₂ := tetraPopulation_sum_sq x hx
  exact (by
    simpa only [Fin.sum_univ_four, Complex.norm_def, sicBound] using
      tetrahedral_sqrt_sum_le _ _ _ _ (hp 0) (hp 1) (hp 2) (hp 3)
        (by simpa only [Fin.sum_univ_four] using hs)
        (by simpa only [Fin.sum_univ_four] using hs₂))

private theorem rowAffinity_le (ψ : TwoQubitBasis → ℂ) (i : Fin 4) :
    rowAffinity ψ i ≤ rowRadius ψ i * sicBound := by
  by_cases hi : 0 < rowRadius ψ i
  · rw [rowAffinity_eq ψ i hi]
    exact mul_le_mul_of_nonneg_left (tetraAffinity_le _ (normalizedRow_norm ψ i hi)) hi.le
  · have hz : rowRadius ψ i = 0 := le_antisymm (le_of_not_gt hi) (rowRadius_nonneg ψ i)
    have hnorm : ∑ b, Complex.normSq (conditionalVector ψ i b) = 0 := by
      rw [← rowRadius_sq, hz, zero_pow two_ne_zero]
    have hzero : conditionalVector ψ i = 0 := by
      funext b
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Complex.normSq_nonneg
          (conditionalVector ψ i b))).mp hnorm b (Finset.mem_univ b))
    simp [rowAffinity, conditional_output, hzero, hz]

private theorem marginal_defect (ψ : TwoQubitBasis → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    (∑ i, (rowRadius ψ i - (1 / 2 : ℝ)) ^ 2) = 2 - ∑ i, rowRadius ψ i := by
  simp_rw [show ∀ x : ℝ, (x - 1 / 2) ^ 2 = x ^ 2 - x + 1 / 4 by intro x; ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, rowRadius_sq_sum ψ hψ]
  norm_num
  ring

/-- The root-sum bound for the actual product tetrahedral analysis frame. -/
theorem productSic_affinity_le (ψ : TwoQubitBasis → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    (∑ x, ‖(productSicFrame *ᵥ ψ) x‖) ≤ 2 * sicBound := by
  have hr : ∑ i, rowRadius ψ i ≤ 2 :=
    sub_nonneg.mp (marginal_defect ψ hψ ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ = ∑ i, rowAffinity ψ i := by rw [Fintype.sum_prod_type]; rfl
    _ ≤ ∑ i, rowRadius ψ i * sicBound := Finset.sum_le_sum fun i _ => rowAffinity_le ψ i
    _ = (∑ i, rowRadius ψ i) * sicBound := by rw [Finset.sum_mul]
    _ ≤ 2 * sicBound := mul_le_mul_of_nonneg_right hr sicBound_pos.le

/-- Product root-sum saturation fixes every marginal to one quarter and every
normalized conditional to one of the four tetrahedral extremal populations. -/
theorem productSic_affinity_eq_necessary
    (ψ : TwoQubitBasis → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1)
    (heq : (∑ x, ‖(productSicFrame *ᵥ ψ) x‖) = 2 * sicBound) :
    (∀ i, rowRadius ψ i = 1 / 2) ∧
    ∀ i, ∃ k : Fin 4, ∀ j,
      Complex.normSq ((productSicFrame *ᵥ ψ) (i, j)) = if j = k then 1 / 8 else 1 / 24 := by
  have hsum : ∑ i, rowAffinity ψ i = 2 * sicBound := by
    simpa only [Fintype.sum_prod_type, rowAffinity] using heq
  have hrows : (∑ i, rowAffinity ψ i) ≤ (∑ i, rowRadius ψ i) * sicBound := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => rowAffinity_le ψ i
  have hrad : ∑ i, rowRadius ψ i = 2 := by
    have hup : ∑ i, rowRadius ψ i ≤ 2 :=
      sub_nonneg.mp (marginal_defect ψ hψ ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hsum] at hrows
    exact le_antisymm hup ((mul_le_mul_iff_left₀ sicBound_pos).mp hrows)
  have hflat (i : Fin 4) : rowRadius ψ i = 1 / 2 := by
    have hd := marginal_defect ψ hψ
    rw [hrad, sub_self] at hd
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (rowRadius ψ i - 1 / 2))).mp
      hd i (Finset.mem_univ i)
    nlinarith only [hz]
  refine ⟨hflat, fun i => ?_⟩
  have hi : 0 < rowRadius ψ i := by rw [hflat]; norm_num
  have hzero : ∑ i, (rowRadius ψ i * sicBound - rowAffinity ψ i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hrad, hsum, sub_self]
  have hroweq : rowAffinity ψ i = rowRadius ψ i * sicBound := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr
      (rowAffinity_le ψ j))).mp hzero i (Finset.mem_univ i)
    linarith
  rw [rowAffinity_eq ψ i hi] at hroweq
  have hv := normalizedRow_norm ψ i hi
  have hroot := (mul_right_inj' hi.ne').mp hroweq
  have hp (j : Fin 4) : 0 ≤ tetraPopulation (normalizedRow ψ i) j ∧
      tetraPopulation (normalizedRow ψ i) j ≤ 1 / 2 :=
    ⟨tetraPopulation_nonneg _ _, tetraPopulation_le_half _ hv _⟩
  obtain ⟨k, hk⟩ := (tetrahedral_sqrt_sum_eq_iff _ hp
    (tetraPopulation_sum _ hv) (tetraPopulation_sum_sq _ hv)).mp (by
      simpa only [Complex.norm_def, tetraPopulation, sicBound] using hroot)
  refine ⟨k, fun j => ?_⟩
  rw [conditional_output, conditionalVector_eq_normalizedRow ψ i hi, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    ← pow_two, hflat]
  change (1 / 2 : ℝ)^2 * tetraPopulation (normalizedRow ψ i) j = _
  rw [hk]
  split <;> norm_num

/-- The unnormalized two-use product witness ceiling on arbitrary unitary diagonals. -/
theorem productSic_unitary_le (U : Matrix ProductSicIndex ProductSicIndex ℂ)
    (hU : U * Uᴴ = 1) :
    let d := fun i => U i i
    (star d ⬝ᵥ productProjector *ᵥ d).re ≤ 4 * (2 + Real.sqrt 3) := by
  dsimp only
  rw [← productProjector_frame, ← sicBound_sq, ← show ∀ x : ℝ, (2 * x)^2 = 4*x^2 by intro x; ring]
  exact productFrame_polydisc_gram_le _ _ productSic_affinity_le _
    (unitary_diagonal_norm_le_one U hU)

/-- An arbitrary joint unitary which attains the two-use product witness is diagonal. -/
theorem productSic_unitary_eq_diagonal (U : Matrix ProductSicIndex ProductSicIndex ℂ)
    (hU : U * Uᴴ = 1)
    (heq : let d := fun i => U i i
      (star d ⬝ᵥ productProjector *ᵥ d).re = 4 * (2 + Real.sqrt 3)) :
    (∀ i, ‖U i i‖ = 1) ∧ U = diagonal (fun i => U i i) := by
  have hP : productProjectorᴴ = productProjector := by
    simp [productProjector, Matrix.conjTranspose_kronecker, tetraP_herm]
  have hPP : productProjector * productProjector = productProjector := by
    rw [productProjector, ← Matrix.mul_kronecker_mul, tetraP_sq]
  have hdiag (i : ProductSicIndex) : 0 < (productProjector i i).re := by
    norm_num [productProjector, Matrix.kroneckerMap_apply, tetraP_diag, Complex.div_re]
  have hphase (z : ProductSicIndex → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
      (star z ⬝ᵥ productProjector *ᵥ z).re ≤ 4 * (2 + Real.sqrt 3) := by
    rw [← productProjector_frame, ← sicBound_sq, ← show ∀ x : ℝ, (2 * x)^2 = 4*x^2 by intro x; ring]
    exact productFrame_polydisc_gram_le _ _ productSic_affinity_le z fun i => (hz i).le
  obtain ⟨hflat, hoff⟩ := unitary_diagonal_projection_eq productProjector hP hPP hdiag _
    hphase U hU heq
  refine ⟨hflat, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · rw [hoff i j hij, Matrix.diagonal_apply_ne _ hij]

private theorem normalized_dual_probe (z : ProductSicIndex → ℂ)
    (heq : (star z ⬝ᵥ productProjector *ᵥ z).re = 4 * (2 + Real.sqrt 3)) :
    ∃ ψ : TwoQubitBasis → ℂ, (∑ x, Complex.normSq (ψ x)) = 1 ∧
      star z ⬝ᵥ (productSicFrame *ᵥ ψ) = ((2 * sicBound : ℝ) : ℂ) := by
  let g : TwoQubitBasis → ℂ := productSicFrameᴴ *ᵥ z
  let r := 2 * sicBound
  have hr : 0 < r := mul_pos (by norm_num) sicBound_pos
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hgram := gram_quadratic_eq productSicFrameᴴ z
  rw [Matrix.conjTranspose_conjTranspose, productProjector_frame, heq] at hgram
  have hg : (∑ x, Complex.normSq (g x)) = r ^ 2 := by
    simp only [g, ← Complex.sq_norm, ← hgram]
    dsimp [r]
    rw [mul_pow, sicBound_sq]
    ring
  let ψ (x : TwoQubitBasis) : ℂ := g x / (r : ℂ)
  refine ⟨ψ, ?_, ?_⟩
  · simp only [ψ, Complex.normSq_div, Complex.normSq_ofReal, ← pow_two]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, hg]
    exact mul_inv_cancel₀ (pow_ne_zero _ hr.ne')
  · rw [Matrix.dotProduct_mulVec]
    have hadj : star z ᵥ* productSicFrame = star g := by
      simpa only [g, Matrix.conjTranspose_conjTranspose] using
        (Matrix.star_mulVec productSicFrameᴴ z).symm
    rw [hadj]
    calc
      star g ⬝ᵥ ψ = (∑ x, (Complex.normSq (g x) : ℂ)) / (r : ℂ) := by
        rw [dotProduct, div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        simp only [ψ, Pi.star_apply, div_eq_mul_inv, ← mul_assoc]
        rw [mul_comm (star (g x)) (g x), ← Complex.mul_conj]
        rfl
      _ = (r : ℂ) := by
        rw [← Complex.ofReal_sum, hg, Complex.ofReal_pow, pow_two, mul_div_cancel_right₀ _ hrc]

private theorem complex_eq_of_re_eq_norm (w : ℂ) (h : w.re = ‖w‖) :
    w = (‖w‖ : ℂ) := by
  have hs : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hi : w.im = 0 := by rw [← h] at hs; nlinarith
  apply Complex.ext <;> simp [h, hi]

/-- The maximizing phases agree coordinatewise with a saturating normalized
two-qubit frame output. The alignment is valid at every product outcome. -/
theorem productSic_phase_eq_probe (z : ProductSicIndex → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (heq : (star z ⬝ᵥ productProjector *ᵥ z).re = 4 * (2 + Real.sqrt 3)) :
    ∃ ψ : TwoQubitBasis → ℂ, (∑ x, Complex.normSq (ψ x)) = 1 ∧
      (∑ x, ‖(productSicFrame *ᵥ ψ) x‖) = 2 * sicBound ∧
      ∀ i, (productSicFrame *ᵥ ψ) i = (‖(productSicFrame *ᵥ ψ) i‖ : ℂ) * z i := by
  obtain ⟨ψ, hψ, hd⟩ := normalized_dual_probe z heq
  let y : ProductSicIndex → ℂ := productSicFrame *ᵥ ψ
  have hsum : (∑ i, (star (z i) * y i).re) = 2 * sicBound := by
    have h := congrArg Complex.re hd
    simpa only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.ofReal_re, y] using h
  have hnorm (i : ProductSicIndex) : ‖star (z i) * y i‖ = ‖y i‖ := by simp [hz]
  have hle (i : ProductSicIndex) : (star (z i) * y i).re ≤ ‖y i‖ :=
    (Complex.re_le_norm _).trans_eq (hnorm i)
  have hflat : (∑ i, ‖y i‖) = 2 * sicBound :=
    le_antisymm (productSic_affinity_le ψ hψ) (hsum ▸ Finset.sum_le_sum fun i _ => hle i)
  refine ⟨ψ, hψ, hflat, fun i => ?_⟩
  have hgap : (∑ j, (‖y j‖ - (star (z j) * y j).re)) = 0 := by
    rw [Finset.sum_sub_distrib, hflat, hsum, sub_self]
  have hlocal := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hle j))).mp
    hgap i (Finset.mem_univ i)
  have halign : (star (z i) * y i).re = ‖star (z i) * y i‖ := by rw [hnorm i]; linarith
  have hphase := complex_eq_of_re_eq_norm _ halign
  rw [hnorm i] at hphase
  have hunit : (Complex.normSq (z i) : ℂ) = 1 := by
    simp [Complex.normSq_eq_norm_sq, hz]
  change y i = _
  calc
    y i = z i * (star (z i) * y i) := by
      rw [← mul_assoc]
      change y i = (z i * conj (z i)) * y i
      rw [Complex.mul_conj, hunit, one_mul]
    _ = _ := by rw [hphase, mul_comm]

/-- Attainment by an arbitrary joint unitary forces a diagonal action and one
saturating two-qubit probe, including its uniform marginal and special outcome
in each conditional row. -/
theorem productSic_unitary_eq_probe (U : Matrix ProductSicIndex ProductSicIndex ℂ)
    (hU : U * Uᴴ = 1)
    (heq : let d := fun i => U i i
      (star d ⬝ᵥ productProjector *ᵥ d).re = 4 * (2 + Real.sqrt 3)) :
    U = diagonal (fun i => U i i) ∧
      ∃ ψ : TwoQubitBasis → ℂ,
        (∑ x, Complex.normSq (ψ x)) = 1 ∧
        (∀ i, rowRadius ψ i = 1 / 2) ∧
        (∀ i, ∃ k : Fin 4, ∀ j,
          Complex.normSq ((productSicFrame *ᵥ ψ) (i, j)) = if j = k then 1 / 8 else 1 / 24) ∧
        ∀ i, (productSicFrame *ᵥ ψ) i = (‖(productSicFrame *ᵥ ψ) i‖ : ℂ) * U i i := by
  obtain ⟨hflat, hdiag⟩ := productSic_unitary_eq_diagonal U hU heq
  obtain ⟨ψ, hψ, hsat, halign⟩ := productSic_phase_eq_probe _ hflat heq
  obtain ⟨hmarg, hrows⟩ := productSic_affinity_eq_necessary ψ hψ hsat
  exact ⟨hdiag, ψ, hψ, hmarg, hrows, halign⟩

/-- The single-qubit tetrahedral responses reconstruct all matrix entries. -/
theorem tetraSic_reconstruction (R : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    (∑ i, (tetraW * R * tetraWᴴ) i i * (tetraW i a * star (tetraW i b))) =
      ((if a = b then R.trace else 0) + R b a) / 6 := by
  calc
    _ = ∑ c, ∑ d, R c d *
        (∑ i, (tetraW i c * star (tetraW i d)) * (tetraW i a * star (tetraW i b))) := by
      conv_rhs => rw [Finset.sum_comm]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp_rw [tetraW_fourth_moment]
      fin_cases a <;> fin_cases b <;>
        norm_num [Matrix.trace, Fin.sum_univ_two] <;> ring

private theorem tetraSic_response_injective (R : Matrix (Fin 2) (Fin 2) ℂ)
    (hR : ∀ i, (tetraW * R * tetraWᴴ) i i = 0) : R = 0 := by
  have hz (a b : Fin 2) : (if a = b then R.trace else 0) + R b a = 0 := by
    have h := tetraSic_reconstruction R a b
    simp only [hR, zero_mul, Finset.sum_const_zero] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right (by norm_num)
  have htrace : R.trace = R 0 0 + R 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  have ht : R.trace = 0 := by
    have h0 := hz 0 0
    have h1 := hz 1 1
    simp only [if_true] at h0 h1
    linear_combination (h0 + h1 + htrace) / 3
  ext i j
  have h := hz j i
  rw [ht] at h
  simpa only [ite_self, zero_add, Matrix.zero_apply] using h

noncomputable def probeMatrix (ψ : TwoQubitBasis → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => ψ (a, b)

private theorem conditionalVector_eq_mul (ψ : TwoQubitBasis → ℂ) (i : Fin 4) (b : Fin 2) :
    conditionalVector ψ i b = (tetraW * probeMatrix ψ) i b := rfl

/-- The uniform first SIC marginal forces the first reduced qubit to be maximally mixed. -/
theorem uniform_marginal_is_maximally_mixed (ψ : TwoQubitBasis → ℂ)
    (h : ∀ i, rowRadius ψ i = 1 / 2) :
    probeMatrix ψ * (probeMatrix ψ)ᴴ =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hscalar (i : Fin 4) :
      (tetraW * (probeMatrix ψ * (probeMatrix ψ)ᴴ) * tetraWᴴ) i i = (1 / 4 : ℂ) := by
    rw [show tetraW * (probeMatrix ψ * (probeMatrix ψ)ᴴ) * tetraWᴴ =
      (tetraW * probeMatrix ψ) * (tetraW * probeMatrix ψ)ᴴ by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]]
    rw [Matrix.mul_apply]
    change (∑ b, conditionalVector ψ i b * conj (conditionalVector ψ i b)) = _
    simp only [Complex.mul_conj, ← Complex.ofReal_sum, ← rowRadius_sq, h]
    norm_num
  apply sub_eq_zero.mp
  apply tetraSic_response_injective
  intro i
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.sub_apply, hscalar, tetraW_gram, Matrix.smul_apply, tetraP_diag, smul_eq_mul]
  norm_num

private theorem vector_at_sic_ray (v : Fin 2 → ℂ) (k : Fin 4)
    (hv : ∑ b, Complex.normSq (v b) = 1 / 4)
    (hmax : Complex.normSq ((tetraW *ᵥ v) k) = 1 / 8) :
    ∀ b, v b = (2 * (tetraW *ᵥ v) k) * conj (tetraW k b) := by
  let w := (tetraW *ᵥ v) k
  let c := 2 * w
  have hc : Complex.normSq c = 1 / 2 := by
    simp only [c, Complex.normSq_mul, w, hmax]
    norm_num [Complex.normSq_ofNat]
  have hcross : (conj c * w).re = 1 / 4 := by
    rw [show conj c * w = 2 * (w * conj w) by
      rw [show c = 2 * w from rfl, map_mul, Complex.conj_ofNat]
      ring, Complex.mul_conj]
    have hw : Complex.normSq w = 1 / 8 := hmax
    rw [hw]
    norm_num [Complex.mul_re]
  have hpoint (b : Fin 2) :
      Complex.normSq (v b - c * conj (tetraW k b)) =
        Complex.normSq (v b) + Complex.normSq c * Complex.normSq (tetraW k b) -
          2 * (conj c * (tetraW k b * v b)).re := by
    rw [Complex.normSq_sub]
    simp only [Complex.normSq_conj, map_mul, starRingEnd_self_apply]
    congr 2
    ring_nf
  have hdefect : (∑ b, Complex.normSq (v b - c * conj (tetraW k b))) = 0 := by
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hv, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
    change 1 / 4 + Complex.normSq c * (∑ b, Complex.normSq (tetraW k b)) -
      2 * (conj c * w).re = 0
    rw [hc, hcross, Fin.sum_univ_two, tetraW_row_normSq]
    norm_num
  intro b
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg
      (v j - c * conj (tetraW k j)))).mp hdefect b (Finset.mem_univ b)))

/-- Each conditional qubit of a saturating probe is proportional to the
conjugate of the appropriate tetrahedral row, with its scale fixed. -/
theorem productSic_eq_conditional_rays (ψ : TwoQubitBasis → ℂ)
    (hm : ∀ i, rowRadius ψ i = 1 / 2)
    (hr : ∀ i, ∃ k : Fin 4, ∀ j,
      Complex.normSq ((productSicFrame *ᵥ ψ) (i, j)) = if j = k then 1 / 8 else 1 / 24) :
    ∃ k : Fin 4 → Fin 4, ∃ c : Fin 4 → ℂ,
      (∀ i, Complex.normSq (c i) = 1 / 2) ∧
      ∀ i b, conditionalVector ψ i b = c i * conj (tetraW (k i) b) := by
  choose k hk using hr
  let c : Fin 4 → ℂ := fun i => 2 * (productSicFrame *ᵥ ψ) (i, k i)
  have hp (i : Fin 4) : Complex.normSq ((productSicFrame *ᵥ ψ) (i, k i)) = 1 / 8 := by
    simp only [hk i, if_true]
  refine ⟨k, c, fun i => ?_, fun i b => ?_⟩
  · simp only [c, Complex.normSq_mul, hp i]
    norm_num [Complex.normSq_ofNat]
  · have hv : ∑ b, Complex.normSq (conditionalVector ψ i b) = 1 / 4 := by
      rw [← rowRadius_sq, hm i]
      norm_num
    have he : Complex.normSq ((tetraW *ᵥ conditionalVector ψ i) (k i)) = 1 / 8 := by
      rw [← conditional_output, hp i]
    simpa only [c, conditional_output] using vector_at_sic_ray _ _ hv he b

private theorem tetraP_entry_ne_zero (i j : Fin 4) : tetraP i j ≠ 0 := by
  by_cases h : i = j
  · subst j
    rw [tetraP_diag]
    norm_num
  · intro hz
    have hp := tetraP_offdiag_norm_sq i j h
    rw [hz, norm_zero] at hp
    norm_num at hp

/-- A saturating flat vector is described by four conditional rays, whose
relative overlaps preserve the actual tetrahedral Gram matrix. -/
theorem productSic_phase_monomial_data (z : ProductSicIndex → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (heq : (star z ⬝ᵥ productProjector *ᵥ z).re = 4 * (2 + Real.sqrt 3)) :
    ∃ k : Fin 4 → Fin 4, ∃ u : Fin 4 → ℂ, Function.Injective k ∧ (∀ i, ‖u i‖ = 1) ∧
      (∀ i j, tetraP i j = u i * star (u j) * star (tetraP (k i) (k j))) ∧
      ∀ i j, z (i, j) = u i * phaseMatrix tetraH j (k i) := by
  obtain ⟨ψ, hψ, hsat, halign⟩ := productSic_phase_eq_probe z hz heq
  obtain ⟨hm, hr⟩ := productSic_affinity_eq_necessary ψ hψ hsat
  obtain ⟨k, c, hc, hcond⟩ := productSic_eq_conditional_rays ψ hm hr
  let s : ℝ := Real.sqrt 2
  let u (i : Fin 4) : ℂ := (s : ℂ) * c i
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsc : (s : ℂ) * (s : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, ← pow_two, hs]
    norm_cast
  have hns (i : Fin 4) : Complex.normSq (u i) = 1 := by
    simp only [u, Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two, hs, hc]
    norm_num
  have hu (i : Fin 4) : ‖u i‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [Complex.sq_norm, hns, one_pow]
  have hV := uniform_marginal_is_maximally_mixed ψ hm
  have hgram : (tetraW * probeMatrix ψ) * (tetraW * probeMatrix ψ)ᴴ =
      (1 / 2 : ℂ) • tetraP := by
    calc
      _ = tetraW * (probeMatrix ψ * (probeMatrix ψ)ᴴ) * tetraWᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, tetraW_gram]
  have hA (i j : Fin 4) : tetraP i j = u i * star (u j) * star (tetraP (k i) (k j)) := by
    have h := congrFun (congrFun hgram i) j
    change ((tetraW * probeMatrix ψ) * (tetraW * probeMatrix ψ)ᴴ) i j =
      (1 / 2 : ℂ) * tetraP i j at h
    rw [Matrix.mul_apply] at h
    change (∑ b, conditionalVector ψ i b * star (conditionalVector ψ j b)) =
      (1 / 2 : ℂ) * tetraP i j at h
    have hx : (∑ b, conditionalVector ψ i b * star (conditionalVector ψ j b)) =
        (c i * star (c j)) * star (tetraP (k i) (k j)) := by
      rw [← tetraW_gram, Matrix.mul_apply, star_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      simp only [hcond, Matrix.conjTranspose_apply, Complex.star_def, map_mul, starRingEnd_self_apply]
      ring
    rw [hx] at h
    calc
      tetraP i j = 2 * ((1 / 2 : ℂ) * tetraP i j) := by ring
      _ = 2 * ((c i * star (c j)) * star (tetraP (k i) (k j))) := by rw [h]
      _ = _ := by
        simp only [u, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal]
        rw [show 2 * (c i * conj (c j) * conj (tetraP (k i) (k j))) =
          ((s : ℂ) * (s : ℂ)) * (c i * conj (c j) * conj (tetraP (k i) (k j))) by rw [hsc]]
        ring
  have hinj : Function.Injective k := by
    intro i j hij
    by_contra hne
    have h := congrArg Complex.normSq (hA i j)
    simp only [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, hns, one_mul,
      hij, tetraP_diag] at h
    rw [Complex.normSq_eq_norm_sq, tetraP_offdiag_norm_sq i j hne] at h
    norm_num [Complex.normSq_div, Complex.normSq_ofNat] at h
  refine ⟨k, u, hinj, hu, hA, fun i j => ?_⟩
  have houtput : (productSicFrame *ᵥ ψ) (i, j) = c i * tetraP j (k i) := by
    rw [conditional_output, Matrix.mulVec, dotProduct, ← tetraW_gram, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by
      simp only [hcond, Matrix.conjTranspose_apply, Complex.star_def]
      ring
  have hcn : c i ≠ 0 := by
    intro hzero
    have h := hc i
    rw [hzero, Complex.normSq_zero] at h
    norm_num at h
  have hphase : c i / (‖c i‖ : ℂ) = u i := by
    have hsnonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hnorm := hu i
    change ‖(s : ℂ) * c i‖ = 1 at hnorm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsnonneg] at hnorm
    apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hcn))).2
    change c i = ((s : ℂ) * c i) * (‖c i‖ : ℂ)
    calc
      _ = ((s * ‖c i‖ : ℝ) : ℂ) * c i := by rw [hnorm, Complex.ofReal_one, one_mul]
      _ = _ := by rw [Complex.ofReal_mul]; ring
  have hne : (productSicFrame *ᵥ ψ) (i, j) ≠ 0 := by
    rw [houtput]
    exact mul_ne_zero hcn (tetraP_entry_ne_zero j (k i))
  calc
    z (i, j) = (productSicFrame *ᵥ ψ) (i, j) / (‖(productSicFrame *ᵥ ψ) (i, j)‖ : ℂ) := by
      symm
      apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))).2
      exact (halign (i, j)).trans (mul_comm _ _)
    _ = _ := by
      rw [houtput, norm_mul, Complex.ofReal_mul, mul_div_mul_comm, hphase, tetraP_flatten_eq_phaseMatrix]

#print axioms productSic_affinity_eq_necessary
#print axioms productSic_unitary_le
#print axioms productSic_unitary_eq_diagonal
#print axioms productSic_unitary_eq_probe
#print axioms uniform_marginal_is_maximally_mixed
#print axioms productSic_eq_conditional_rays
#print axioms productSic_phase_monomial_data

end CollectiveClassification
end FixedMarginal
