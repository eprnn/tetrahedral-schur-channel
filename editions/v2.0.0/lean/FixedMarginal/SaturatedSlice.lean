import FixedMarginal.UniquePhases
import FixedMarginal.Polydisc
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp

open scoped BigOperators Matrix Kronecker

namespace FixedMarginal

/-- Projection acceptance on a one-site slice whose entries are phases.
The factor of four normalizes that slice to a unit vector. -/
noncomputable def tetraSliceScore (z : Fin 4 → ℂ) : ℝ :=
  (∑ j, Complex.normSq ((tetraWᴴ *ᵥ z) j)) / 4

noncomputable def tetraSliceQ : ℝ := (2 + Real.sqrt 3) / 4

theorem tetraSliceScore_eq_quadratic (z : Fin 4 → ℂ) :
    tetraSliceScore z = (star z ⬝ᵥ tetraP *ᵥ z).re / 4 := by
  have h := gram_quadratic_eq tetraWᴴ z
  rw [Matrix.conjTranspose_conjTranspose, tetraW_gram] at h
  rw [tetraSliceScore, h]
  simp only [Complex.sq_norm]

/-- The actual one-site projection on a normalized flat table is the
average of the sixteen individual slice scores. Reordering the factors
gives the other two sites with the same identity. -/
theorem tetraSliceScore_average_eq_lifted (z : Fin 4 × (Fin 4 × Fin 4) → ℂ) :
    (star z ⬝ᵥ (tetraP ⊗ₖ (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)) *ᵥ z).re / 64 =
      (∑ j, ∑ k, tetraSliceScore (fun i => z (i, j, k))) / 16 := by
  let S := (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)
  have hact (i : Fin 4) (x : Fin 4 × Fin 4) :
      ((tetraP ⊗ₖ S) *ᵥ z) (i, x) =
        (tetraP *ᵥ (fun a => z (a, x))) i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, S, Matrix.one_apply,
      mul_ite, ite_mul]
  have he :
      (star z ⬝ᵥ (tetraP ⊗ₖ S) *ᵥ z).re =
        ∑ x : Fin 4 × Fin 4,
          (star (fun a => z (a, x)) ⬝ᵥ tetraP *ᵥ (fun a => z (a, x))).re := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply]
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_congr rfl (fun i _ => by rw [hact])
  rw [show (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) = S from rfl, he,
    Fintype.sum_prod_type]
  simp only [tetraSliceScore_eq_quadratic, ← Finset.sum_mul, div_eq_mul_inv]
  ring

private theorem eq_of_sum_eq_card_mul {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (c : ℝ) (hf : ∀ i, f i ≤ c)
    (h : (∑ i, f i) = (Fintype.card ι : ℝ) * c) : ∀ i, f i = c := by
  classical
  have hz : (∑ i, (c - f i)) = 0 := by
    rw [Finset.sum_sub_distrib, h]
    simp
  intro i
  have hi : c - f i ≤ ∑ j, (c - f j) :=
    Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hf j)) (Finset.mem_univ i)
  rw [hz] at hi
  linarith only [hi, hf i]

/-- Every slice of a saturated family is a phase-matrix column up to its
own common phase. The double average is the one-site marginal acceptance,
with the other two sites fixed to each of their sixteen basis labels. -/
theorem saturated_tetra_phase_line_of_average
    (f : Fin 4 → Fin 4 → Fin 4 → ℂ)
    (hf : ∀ j k i, ‖f j k i‖ = 1)
    (h : (∑ j, ∑ k, tetraSliceScore (f j k)) / 16 = tetraSliceQ) :
    ∀ j k, ∃ (v : Fin 4) (c : ℂ), ‖c‖ = 1 ∧
      ∀ i, f j k i = c * phaseMatrix tetraH i v := by
  let score (x : Fin 4 × Fin 4) := tetraSliceScore (f x.1 x.2)
  have hle (x : Fin 4 × Fin 4) : score x ≤ tetraSliceQ := by
    exact div_le_div_of_nonneg_right (tetraW_flat_normSq_le _ (hf x.1 x.2)) (by norm_num)
  have hsum : (∑ x, score x) = (Fintype.card (Fin 4 × Fin 4) : ℝ) * tetraSliceQ := by
    rw [Fintype.sum_prod_type]
    simp only [score, Fintype.card_prod, Fintype.card_fin, Nat.reduceMul, Nat.cast_ofNat]
    linarith only [h]
  intro j k
  have he := eq_of_sum_eq_card_mul score tetraSliceQ hle hsum (j, k)
  change tetraSliceScore (f j k) = tetraSliceQ at he
  unfold tetraSliceScore tetraSliceQ at he
  have hmax : (∑ i, Complex.normSq ((tetraWᴴ *ᵥ f j k) i)) = 2 + Real.sqrt 3 := by
    linarith only [he]
  obtain ⟨v, c, hc, hv⟩ := tetraW_phase_maximizer_necessity _ (hf j k) hmax
  refine ⟨v, c, hc, fun i => ?_⟩
  rw [hv, tetraP_flatten_eq_phaseMatrix]

private theorem phaseMatrix_eq_one_add_numerator : phaseMatrix tetraH = 1 + tetraNumerator := by
  have hpositive : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hnonzero : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast hpositive.ne'
  have hscale : rootThree * tetraScale = 1 := by
    change (Real.sqrt 3 : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = 1
    rw [Complex.ofReal_div, Complex.ofReal_one, mul_one_div, div_self hnonzero]
  rw [phaseMatrix, tetraH, smul_smul, hscale, one_smul]

/-- Every entry of the phase matrix is a fourth root of unity. -/
theorem tetra_phaseMatrix_pow_four (i j : Fin 4) :
    (phaseMatrix tetraH i j) ^ 4 = 1 := by
  rw [phaseMatrix_eq_one_add_numerator]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.add_apply, Matrix.one_apply, tetraNumerator, neg_pow, Complex.I_pow_four]

theorem tetra_phaseMatrix_row_zero (j : Fin 4) : phaseMatrix tetraH 0 j = 1 := by
  rw [phaseMatrix_eq_one_add_numerator]
  fin_cases j <;> norm_num [Matrix.add_apply, Matrix.one_apply, tetraNumerator]

/-- The phase of a saturated line can be chosen to be its first entry. -/
theorem tetra_phase_line_base_zero (line : Fin 4 → ℂ)
    (hline : ∃ (v : Fin 4) (c : ℂ), ‖c‖ = 1 ∧
      ∀ i, line i = c * phaseMatrix tetraH i v) :
    ∃ v : Fin 4, ∀ i, line i = line 0 * phaseMatrix tetraH i v := by
  obtain ⟨v, c, _, h⟩ := hline
  have h0 : line 0 = c := by rw [h, tetra_phaseMatrix_row_zero, mul_one]
  exact ⟨v, fun i => by rw [h0, h]⟩

private theorem tetra_line_pow_four_constant (line : Fin 4 → ℂ)
    (hline : ∃ (v : Fin 4) (c : ℂ), ‖c‖ = 1 ∧
      ∀ i, line i = c * phaseMatrix tetraH i v) (i j : Fin 4) :
    line i ^ 4 = line j ^ 4 := by
  obtain ⟨v, c, _, h⟩ := hline
  simp only [h, mul_pow, tetra_phaseMatrix_pow_four, mul_one]

/-- Saturating all three one-site marginal acceptances classifies all 48
lines as phase-matrix columns. Dividing by one common unit phase then
places every entry of the entire table among the fourth roots of unity. -/
theorem saturated_tetra_phase_table (z : Fin 4 → Fin 4 → Fin 4 → ℂ)
    (hz : ∀ i j k, ‖z i j k‖ = 1)
    (hfirst : (∑ j, ∑ k, tetraSliceScore (fun i => z i j k)) / 16 = tetraSliceQ)
    (hsecond : (∑ i, ∑ k, tetraSliceScore (fun j => z i j k)) / 16 = tetraSliceQ)
    (hthird : (∑ i, ∑ j, tetraSliceScore (z i j)) / 16 = tetraSliceQ) :
    (∀ j k, ∃ (v : Fin 4) (c : ℂ), ‖c‖ = 1 ∧
      ∀ i, z i j k = c * phaseMatrix tetraH i v) ∧
    (∀ i k, ∃ (v : Fin 4) (c : ℂ), ‖c‖ = 1 ∧
      ∀ j, z i j k = c * phaseMatrix tetraH j v) ∧
    (∀ i j, ∃ (v : Fin 4) (c : ℂ), ‖c‖ = 1 ∧
      ∀ k, z i j k = c * phaseMatrix tetraH k v) ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i j k, (z i j k / c) ^ 4 = 1 := by
  have t₁ := saturated_tetra_phase_line_of_average
    (fun j k i => z i j k) (fun j k i => hz i j k) hfirst
  have t₂ := saturated_tetra_phase_line_of_average
    (fun i k j => z i j k) (fun i k j => hz i j k) hsecond
  have t₃ := saturated_tetra_phase_line_of_average z hz hthird
  refine ⟨t₁, t₂, t₃, z 0 0 0, hz 0 0 0, fun i j k => ?_⟩
  have hc : z 0 0 0 ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hz]
    norm_num
  have hpowers : z i j k ^ 4 = z 0 0 0 ^ 4 := calc
    _ = z 0 j k ^ 4 := tetra_line_pow_four_constant _ (t₁ j k) i 0
    _ = z 0 0 k ^ 4 := tetra_line_pow_four_constant _ (t₂ 0 k) j 0
    _ = _ := tetra_line_pow_four_constant _ (t₃ 0 0) k 0
  rw [div_pow, hpowers, div_self (pow_ne_zero _ hc)]

end FixedMarginal
