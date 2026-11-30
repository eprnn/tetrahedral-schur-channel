import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped BigOperators Matrix

namespace FixedMarginal

abbrev PhaseMatrix := Matrix (Fin 4) (Fin 4) ℂ

noncomputable def rootThree : ℂ := (Real.sqrt 3 : ℝ)

noncomputable def phaseMatrix (H : PhaseMatrix) : PhaseMatrix := 1 + rootThree • H

def phaseOuter (z : Fin 4 → ℂ) : PhaseMatrix := fun i j => z i * star (z j)

private theorem rootThree_sq : rootThree * rootThree = 3 := by
  unfold rootThree
  exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

theorem phaseMatrix_entry_norm (H : PhaseMatrix)
    (hdiag : ∀ i, H i i = 0)
    (hoff : ∀ i j, i ≠ j → ‖H i j‖ = 1 / Real.sqrt 3) :
    ∀ i j, ‖phaseMatrix H i j‖ = 1 := by
  intro i j
  by_cases h : i = j
  · subst j
    simp [phaseMatrix, hdiag]
  · simp [phaseMatrix, h, hoff i j h,
      rootThree, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg 3),
      ne_of_gt (Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num))]

theorem phaseMatrix_average_gram (H : PhaseMatrix)
    (hherm : Hᴴ = H) (hinv : H * H = 1) :
    (1 / 4 : ℂ) • (phaseMatrix H * (phaseMatrix H)ᴴ) =
      1 + (rootThree / 2) • H := by
  have hstar : star rootThree = rootThree := by simp [rootThree]
  simp only [phaseMatrix, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, hstar, hherm, add_mul, mul_add, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv, rootThree_sq, smul_add]
  module

theorem phaseMatrix_outer_average (H : PhaseMatrix)
    (hherm : Hᴴ = H) (hinv : H * H = 1) :
    (∑ j, (1 / 4 : ℂ) • phaseOuter (fun i => phaseMatrix H i j)) =
      1 + (rootThree / 2) • H := by
  rw [← phaseMatrix_average_gram H hherm hinv]
  ext i k
  simp [Matrix.sum_apply, phaseOuter, Matrix.mul_apply, Finset.mul_sum]

/-- The identity itself is the uniform mixture of the real Hadamard phase columns. -/
def dephasedPhases : PhaseMatrix :=
  !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

theorem dephasedPhases_entry_norm : ∀ i j, ‖dephasedPhases i j‖ = 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [dephasedPhases]

theorem dephasedPhases_outer_average :
    (∑ j, (1 / 4 : ℂ) • phaseOuter (fun i => dephasedPhases i j)) = 1 := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [phaseOuter, dephasedPhases, Fin.sum_univ_four, Matrix.one_apply,
      Matrix.cons_val_two, Matrix.cons_val_three]

/-- Interpolation with the dephased state retains an explicit phase decomposition. -/
theorem phaseMatrix_interpolate (H : PhaseMatrix)
    (hherm : Hᴴ = H) (hinv : H * H = 1) (t : ℝ) :
    (∑ j, ((t : ℂ) / 4) • phaseOuter (fun i => phaseMatrix H i j)) +
      (∑ j, ((1 - (t : ℂ)) / 4) • phaseOuter (fun i => dephasedPhases i j)) =
      1 + ((t : ℂ) * rootThree / 2) • H := by
  have h (a : ℂ) (B : PhaseMatrix) :
      (∑ j, (a / 4) • phaseOuter (fun i => B i j)) =
        a • (∑ j, (1 / 4 : ℂ) • phaseOuter (fun i => B i j)) := by
    simp [Finset.smul_sum, smul_smul, div_eq_mul_inv]
  rw [h (t : ℂ) (phaseMatrix H), h (1 - (t : ℂ)) dephasedPhases,
    phaseMatrix_outer_average H hherm hinv, dephasedPhases_outer_average]
  module

/-- Explicit real probability weights and unit-modulus columns for the interpolated matrix. -/
theorem phaseMatrix_convex_decomposition (H : PhaseMatrix)
    (hherm : Hᴴ = H) (hinv : H * H = 1)
    (hdiag : ∀ i, H i i = 0)
    (hoff : ∀ i j, i ≠ j → ‖H i j‖ = 1 / Real.sqrt 3)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∃ (p : Fin 4 ⊕ Fin 4 → ℝ) (z : (Fin 4 ⊕ Fin 4) → Fin 4 → ℂ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      (∀ j i, ‖z j i‖ = 1) ∧
      (∑ j, (p j : ℂ) • phaseOuter (z j)) =
        1 + ((t : ℂ) * rootThree / 2) • H := by
  refine ⟨Sum.elim (fun _ => t / 4) (fun _ => (1 - t) / 4),
    Sum.elim (fun j i => phaseMatrix H i j) (fun j i => dephasedPhases i j),
    ?_, ?_, ?_, ?_⟩
  · intro j
    cases j <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact div_nonneg ht₀ (by norm_num)
    · exact div_nonneg (sub_nonneg.mpr ht₁) (by norm_num)
  · rw [Fintype.sum_sum_type]
    simp
    ring
  · intro j i
    cases j with
    | inl k => exact phaseMatrix_entry_norm H hdiag hoff i k
    | inr k => exact dephasedPhases_entry_norm i k
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    exact phaseMatrix_interpolate H hherm hinv t

end FixedMarginal
