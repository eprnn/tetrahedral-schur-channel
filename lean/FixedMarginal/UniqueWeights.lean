import FixedMarginal.Threshold
import FixedMarginal.Tetrahedron

open scoped BigOperators Matrix

namespace FixedMarginal

private noncomputable def inversePhaseMatrix : PhaseMatrix :=
  (-1 / 2 : ℂ) • (1 - rootThree • tetraH)

private theorem rootThree_mul_self : rootThree * rootThree = 3 := by
  unfold rootThree
  exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

private theorem phaseMatrix_conjTranspose : (phaseMatrix tetraH)ᴴ = phaseMatrix tetraH := by
  have h : star rootThree = rootThree := by simp [rootThree]
  simp [phaseMatrix, Matrix.conjTranspose_smul, tetraH_herm, h]

private theorem phaseMatrix_commutes :
    tetraP * phaseMatrix tetraH = phaseMatrix tetraH * tetraP := by
  simp only [tetraP, tetraGram, phaseMatrix, Matrix.smul_mul, Matrix.mul_smul,
    add_mul, mul_add, one_mul, mul_one, tetraH_sq]
  module

private theorem phaseMatrix_mul_inverse : phaseMatrix tetraH * inversePhaseMatrix = 1 := by
  simp only [inversePhaseMatrix, phaseMatrix, Matrix.smul_mul, Matrix.mul_smul,
    add_mul, mul_sub, one_mul, mul_one, tetraH_sq, smul_smul, rootThree_mul_self]
  module

private theorem inverse_mul_phaseMatrix : inversePhaseMatrix * phaseMatrix tetraH = 1 := by
  have hinv : inversePhaseMatrixᴴ = inversePhaseMatrix := by
    have h : star rootThree = rootThree := by simp [rootThree]
    simp [inversePhaseMatrix, Matrix.conjTranspose_smul, tetraH_herm, h]
  have h := congrArg Matrix.conjTranspose phaseMatrix_mul_inverse
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hinv,
    phaseMatrix_conjTranspose] using h

private theorem recover_diagonal_factor (X : PhaseMatrix) :
    inversePhaseMatrix * (phaseMatrix tetraH * X * phaseMatrix tetraH) *
      inversePhaseMatrix = X := by
  calc
    _ = (inversePhaseMatrix * phaseMatrix tetraH) * X *
        (phaseMatrix tetraH * inversePhaseMatrix) := by simp only [mul_assoc]
    _ = X := by rw [inverse_mul_phaseMatrix, phaseMatrix_mul_inverse, one_mul, mul_one]

/-- Commutation of the tetrahedral phase mixture forces its diagonal weights to be constant.
This implication holds for complex weights, without sign or normalization restrictions. -/
theorem tetraPhase_weights_eq (w : Fin 4 → ℂ)
    (h : tetraP * (phaseMatrix tetraH * Matrix.diagonal w * (phaseMatrix tetraH)ᴴ) =
      (phaseMatrix tetraH * Matrix.diagonal w * (phaseMatrix tetraH)ᴴ) * tetraP) :
    ∀ i j, w i = w j := by
  let Z := phaseMatrix tetraH
  let D := Matrix.diagonal w
  have h₁ : tetraP * Z = Z * tetraP := phaseMatrix_commutes
  have h₂ : Z * (tetraP * D) * Z = Z * (D * tetraP) * Z := calc
    Z * (tetraP * D) * Z = tetraP * (Z * D * Z) := by
      rw [← mul_assoc Z tetraP D, ← h₁]
      simp only [mul_assoc]
    _ = (Z * D * Z) * tetraP := by simpa only [phaseMatrix_conjTranspose] using h
    _ = Z * (D * tetraP) * Z := by
      simp only [mul_assoc]
      rw [← h₁]
  have h₃ : tetraP * D = D * tetraP := by
    have hh := congrArg (fun Y => inversePhaseMatrix * Y * inversePhaseMatrix) h₂
    simpa only [Z, recover_diagonal_factor] using hh
  intro i j
  by_cases hij : i = j
  · rw [hij]
  · have hentry : tetraP i j ≠ 0 := by
      intro hz
      have hnorm := tetraP_offdiag_norm_sq i j hij
      norm_num [hz] at hnorm
    have hmul := congrFun (congrFun h₃ i) j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul] at hmul
    rw [mul_comm (w i)] at hmul
    exact (mul_left_cancel₀ hentry hmul).symm

/-- For normalized weights, the only commuting mixture uses uniform weights. -/
theorem tetraPhase_weights_uniform (w : Fin 4 → ℂ)
    (hw : ∑ i, w i = 1)
    (h : tetraP * (phaseMatrix tetraH * Matrix.diagonal w * (phaseMatrix tetraH)ᴴ) =
      (phaseMatrix tetraH * Matrix.diagonal w * (phaseMatrix tetraH)ᴴ) * tetraP) :
    ∀ i, w i = 1 / 4 := by
  intro i
  have hw' : ∀ j, w j = w i := fun j => tetraPhase_weights_eq w h j i
  have hfact : (4 : ℂ) * w i = 1 := by simpa [hw'] using hw
  calc
    w i = (1 / 4 : ℂ) * ((4 : ℂ) * w i) := by ring
    _ = 1 / 4 := by rw [hfact, mul_one]

/-- The same conclusion for real probability weights. Nonnegativity is unnecessary. -/
theorem tetraPhase_real_weights_uniform (w : Fin 4 → ℝ)
    (hw : ∑ i, w i = 1)
    (h : tetraP * (phaseMatrix tetraH * Matrix.diagonal (fun i => (w i : ℂ)) *
        (phaseMatrix tetraH)ᴴ) =
      (phaseMatrix tetraH * Matrix.diagonal (fun i => (w i : ℂ)) *
        (phaseMatrix tetraH)ᴴ) * tetraP) :
    ∀ i, w i = 1 / 4 := by
  have hw' : ∑ i, (w i : ℂ) = 1 := by exact_mod_cast hw
  intro i
  have hi := tetraPhase_weights_uniform (fun j => (w j : ℂ)) hw' h i
  simpa [Complex.div_re] using congrArg Complex.re hi

end FixedMarginal
