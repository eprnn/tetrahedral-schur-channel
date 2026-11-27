import FixedMarginal.Tetrahedron
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open scoped BigOperators Matrix

namespace FixedMarginal

private noncomputable def t : ℝ := Real.sqrt 3
private noncomputable def a : ℝ := Real.sqrt (1 / 6)
private noncomputable def b : ℝ := Real.sqrt (1 / 3)

private theorem t_sq : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem a_sq : a ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
private theorem b_sq : b ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)

private noncomputable def cubicPhase (s : ℝ) : ℂ := ⟨-1 / 2, s / 2⟩

/-- Tetrahedral qubit analysis matrix with the paper's convention for the sign
of the imaginary Gram entry at zero-based position `(1, 2)`. -/
noncomputable def tetraW : Matrix (Fin 4) (Fin 2) ℂ :=
  !![((t * a : ℝ) : ℂ), 0;
     (a : ℂ), (b : ℂ);
     (a : ℂ), (b : ℂ) * cubicPhase (-t);
     (a : ℂ), (b : ℂ) * cubicPhase t]

/-- The squared amplitude of one outcome of the tetrahedral analysis matrix. -/
noncomputable def tetraPopulation (ψ : Fin 2 → ℂ) (i : Fin 4) : ℝ :=
  Complex.normSq ((tetraW *ᵥ ψ) i)

theorem tetraPopulation_nonneg (ψ : Fin 2 → ℂ) (i : Fin 4) :
    0 ≤ tetraPopulation ψ i := Complex.normSq_nonneg _

private noncomputable def leftPart (ψ : Fin 2 → ℂ) : ℂ := (a : ℂ) * ψ 0
private noncomputable def rightPart (ψ : Fin 2 → ℂ) : ℂ := (b : ℂ) * ψ 1

private theorem population_zero (ψ : Fin 2 → ℂ) :
    tetraPopulation ψ 0 = 3 * Complex.normSq (leftPart ψ) := by
  unfold tetraPopulation
  have h : (tetraW *ᵥ ψ) 0 = (t : ℂ) * leftPart ψ := by
    simp [tetraW, Matrix.mulVec, dotProduct, Fin.sum_univ_two, leftPart, mul_assoc]
  rw [h, Complex.normSq_mul, Complex.normSq_ofReal]
  have ht : t * t = 3 := by simpa [pow_two] using t_sq
  rw [ht]

private theorem population_one (ψ : Fin 2 → ℂ) :
    tetraPopulation ψ 1 = Complex.normSq (leftPart ψ + rightPart ψ) := by
  simp [tetraPopulation, tetraW, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    leftPart, rightPart]

private theorem population_two (ψ : Fin 2 → ℂ) :
    tetraPopulation ψ 2 = Complex.normSq (leftPart ψ + cubicPhase (-t) * rightPart ψ) := by
  simp [tetraPopulation, tetraW, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    leftPart, rightPart, mul_left_comm, mul_comm, mul_assoc]

private theorem population_three (ψ : Fin 2 → ℂ) :
    tetraPopulation ψ 3 = Complex.normSq (leftPart ψ + cubicPhase t * rightPart ψ) := by
  simp [tetraPopulation, tetraW, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    leftPart, rightPart, mul_left_comm, mul_comm, mul_assoc]

private theorem normSq_phase (z w : ℂ) (s : ℝ) (hs : s ^ 2 = 3) :
    Complex.normSq (z + cubicPhase s * w) =
      Complex.normSq z + Complex.normSq w - (z * star w).re + s * (z * star w).im := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, cubicPhase]
  linear_combination (w.re ^ 2 + w.im ^ 2) / 4 * hs

private theorem scaled_norm (ψ : Fin 2 → ℂ) :
    6 * Complex.normSq (leftPart ψ) + 3 * Complex.normSq (rightPart ψ) =
      ∑ j, Complex.normSq (ψ j) := by
  simp only [leftPart, rightPart, Complex.normSq_mul, Complex.normSq_ofReal, Fin.sum_univ_two]
  linear_combination 6 * Complex.normSq (ψ 0) * a_sq + 3 * Complex.normSq (ψ 1) * b_sq

private theorem neg_t_sq : (-t) ^ 2 = 3 := by simpa using t_sq

theorem tetraPopulation_sum (ψ : Fin 2 → ℂ) (h : ∑ j, Complex.normSq (ψ j) = 1) :
    ∑ i, tetraPopulation ψ i = 1 := by
  rw [Fin.sum_univ_four, population_zero, population_one, population_two, population_three,
    Complex.normSq_add, normSq_phase _ _ _ neg_t_sq, normSq_phase _ _ _ t_sq]
  simp only [Complex.star_def]
  linarith only [scaled_norm ψ, h]

/-- The second population moment on every normalized complex qubit. -/
theorem tetraPopulation_sum_sq (ψ : Fin 2 → ℂ) (h : ∑ j, Complex.normSq (ψ j) = 1) :
    ∑ i, tetraPopulation ψ i ^ 2 = 1 / 3 := by
  rw [Fin.sum_univ_four, population_zero, population_one, population_two, population_three,
    Complex.normSq_add, normSq_phase _ _ _ neg_t_sq, normSq_phase _ _ _ t_sq]
  let z := leftPart ψ
  let w := rightPart ψ
  let U := Complex.normSq z
  let V := Complex.normSq w
  let R := (z * star w).re
  let J := (z * star w).im
  change (3 * U) ^ 2 + (U + V + 2 * R) ^ 2 + (U + V - R + -t * J) ^ 2 +
    (U + V - R + t * J) ^ 2 = 1 / 3
  have hcross : R ^ 2 + J ^ 2 = U * V := by
    change (z * star w).re ^ 2 + (z * star w).im ^ 2 = Complex.normSq z * Complex.normSq w
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_mul, Complex.star_def,
      Complex.normSq_conj]
  have hnorm : 6 * U + 3 * V = 1 := (scaled_norm ψ).trans h
  linear_combination 6 * hcross + 2 * J ^ 2 * t_sq + ((6 * U + 3 * V + 1) / 3) * hnorm


set_option maxHeartbeats 600000 in
/-- The frame realizes the Gram convention used by the noisy channel. -/
theorem tetraW_mul_conjTranspose : tetraW * tetraWᴴ = tetraP := by
  have ht0 : 0 < t := Real.sqrt_pos.2 (by norm_num)
  have htinv : 1 / t = t / 3 := by
    field_simp
    nlinarith only [t_sq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, tetraW,
      tetraP, tetraGram, tetraH, tetraScale, tetraNumerator, Matrix.one_apply, cubicPhase,
      ← show t = Real.sqrt 3 from rfl, htinv, Complex.mul_re, Complex.mul_im] <;>
    ring_nf <;> norm_num [a_sq, b_sq, t_sq] <;> ring

theorem tetraW_gram : tetraW * tetraWᴴ = tetraP := tetraW_mul_conjTranspose

/-- The analysis frame is an isometry. -/
theorem tetraW_conjTranspose_mul : tetraWᴴ * tetraW = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, tetraW,
      Matrix.one_apply, Matrix.cons_val_two, Matrix.cons_val_three, cubicPhase,
      Complex.mul_re, Complex.mul_im] <;>
    ring_nf <;> norm_num [a_sq, b_sq, t_sq]

private theorem normSq_dot_le (u v x y : ℂ) :
    Complex.normSq (u * x + v * y) ≤
      (Complex.normSq u + Complex.normSq v) * (Complex.normSq x + Complex.normSq y) := by
  have h : (Complex.normSq u + Complex.normSq v) * (Complex.normSq x + Complex.normSq y) -
      Complex.normSq (u * x + v * y) = Complex.normSq (star v * x - star u * y) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  linarith only [h, Complex.normSq_nonneg (star v * x - star u * y)]

/-- Each analysis row has squared norm one half. -/
theorem tetraW_row_normSq (i : Fin 4) :
    Complex.normSq (tetraW i 0) + Complex.normSq (tetraW i 1) = 1 / 2 := by
  have hdiag := congrArg (fun m : Matrix (Fin 4) (Fin 4) ℂ => (m i i).re)
    tetraW_mul_conjTranspose
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, tetraP_diag,
    Complex.mul_re, Complex.normSq_apply, Complex.star_def] using hdiag

/-- Every outcome probability on a normalized qubit is at most one half. -/
theorem tetraPopulation_le_half (ψ : Fin 2 → ℂ)
    (h : ∑ j, Complex.normSq (ψ j) = 1) (i : Fin 4) :
    tetraPopulation ψ i ≤ 1 / 2 := by
  have hψ : Complex.normSq (ψ 0) + Complex.normSq (ψ 1) = 1 := by
    simpa only [Fin.sum_univ_two] using h
  simpa [tetraPopulation, Matrix.mulVec, dotProduct, Fin.sum_univ_two, tetraW_row_normSq, hψ]
    using normSq_dot_le (tetraW i 0) (tetraW i 1) (ψ 0) (ψ 1)

end FixedMarginal
