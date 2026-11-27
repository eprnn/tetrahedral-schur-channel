import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix ComplexOrder

namespace FixedMarginal

/-- The numerator of the off-diagonal part of Kayser–Luoma–Strunz, Eq. (4).
The basis order and sign in the second row match the displayed matrix. -/
def tetraNumerator : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 1, 1;
     1, 0, Complex.I, -Complex.I;
     1, -Complex.I, 0, Complex.I;
     1, Complex.I, -Complex.I, 0]

noncomputable def tetraScale : ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ)

noncomputable def tetraH : Matrix (Fin 4) (Fin 4) ℂ :=
  tetraScale • tetraNumerator

noncomputable def tetraGram : Matrix (Fin 4) (Fin 4) ℂ := 1 + tetraH

noncomputable def tetraP : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • tetraGram

private theorem tetraNumerator_herm : tetraNumeratorᴴ = tetraNumerator := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tetraNumerator, Matrix.conjTranspose_apply]

private theorem tetraNumerator_sq : tetraNumerator * tetraNumerator = (3 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, tetraNumerator, Fin.sum_univ_four, Matrix.one_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Complex.I_mul_I]

private theorem tetraScale_sq : tetraScale * tetraScale * 3 = 1 := by
  have h : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hn : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)))
  simp only [tetraScale, Complex.ofReal_div, Complex.ofReal_one]
  rw [← h]
  field_simp

theorem tetraH_herm : tetraHᴴ = tetraH := by
  rw [tetraH, Matrix.conjTranspose_smul, tetraNumerator_herm]
  simp [tetraScale]

theorem tetraH_sq : tetraH * tetraH = 1 := by
  rw [tetraH, Matrix.smul_mul, Matrix.mul_smul, smul_smul, tetraNumerator_sq,
    smul_smul, tetraScale_sq, one_smul]

theorem tetraH_diag (i : Fin 4) : tetraH i i = 0 := by
  fin_cases i <;> simp [tetraH, tetraNumerator]

theorem tetraH_offdiag_norm (i j : Fin 4) (h : i ≠ j) :
    ‖tetraH i j‖ = 1 / Real.sqrt 3 := by
  have hscale : ‖tetraScale‖ = 1 / Real.sqrt 3 := by
    simp [tetraScale, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hoff : ‖tetraNumerator i j‖ = 1 := by
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | simp [tetraNumerator]
  simp [tetraH, hscale, hoff]

theorem tetraGram_diag (i : Fin 4) : tetraGram i i = 1 := by
  simp [tetraGram, tetraH_diag]

theorem tetraGram_offdiag (i j : Fin 4) (h : i ≠ j) :
    tetraGram i j = tetraH i j := by
  simp [tetraGram, h]

theorem tetraP_herm : tetraPᴴ = tetraP := by
  simp [tetraP, tetraGram, Matrix.conjTranspose_smul, tetraH_herm]

theorem tetraP_sq : tetraP * tetraP = tetraP := by
  simp only [tetraP, tetraGram, Matrix.smul_mul, Matrix.mul_smul,
    add_mul, mul_add, one_mul, mul_one, tetraH_sq]
  module

theorem tetraGram_eq_two_smul_tetraP : tetraGram = (2 : ℂ) • tetraP := by
  rw [tetraP, smul_smul]
  norm_num

theorem tetraP_diag (i : Fin 4) : tetraP i i = 1 / 2 := by
  simp [tetraP, tetraGram_diag]

theorem tetraP_posSemidef : tetraP.PosSemidef := by
  simpa only [tetraP_herm, tetraP_sq] using Matrix.posSemidef_self_mul_conjTranspose tetraP

theorem tetraGram_posSemidef : tetraGram.PosSemidef := by
  have h : tetraGram = tetraP + tetraP := by
    rw [tetraGram_eq_two_smul_tetraP]
    module
  rw [h]
  exact tetraP_posSemidef.add tetraP_posSemidef

theorem tetraP_trace : tetraP.trace = 2 := by
  norm_num [Matrix.trace, tetraP_diag, Fin.sum_univ_four]

theorem tetraP_offdiag_norm_sq (i j : Fin 4) (h : i ≠ j) :
    ‖tetraP i j‖ ^ 2 = (1 / 12 : ℝ) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [tetraP, Matrix.smul_apply, smul_eq_mul, tetraGram_offdiag i j h,
    norm_mul, norm_div, norm_one, Complex.norm_ofNat, tetraH_offdiag_norm i j h,
    mul_pow, div_pow, one_pow, hs]
  norm_num

end FixedMarginal
