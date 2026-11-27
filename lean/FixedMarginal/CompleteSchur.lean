import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import FixedMarginal.SchurChannels

/-! The Schur symbol of a unitary matrix acts contractively on all amplified
operators, without a Hermiticity or positivity assumption on the input. -/

open scoped BigOperators Matrix Kronecker MatrixOrder ComplexOrder

namespace FixedMarginal

open Matrix

variable {n m a b c : Type*}
variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- On each classical basis index, insert the corresponding column of the
environment matrix, retaining the entire amplified system index. -/
private def controlledColumns (G : Matrix n n ℂ) :
    Matrix ((n × m) × n) (n × m) ℂ :=
  fun i j => if i.1 = j then G i.2 j.1 else 0

private theorem controlledColumns_gram (G : Matrix n n ℂ) :
    (controlledColumns (m := m) G)ᴴ * controlledColumns G =
      diagonal (fun i : n × m => (Gᴴ * G) i.1 i.1) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.mul_apply, controlledColumns, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, apply_ite star]
  · simp [Matrix.mul_apply, controlledColumns, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, apply_ite star, hij, Ne.symm hij, ite_mul]

/-- Compute the Stinespring compression on every input entry, before imposing
any metric or unitarity hypothesis. -/
private theorem controlledColumns_compression
    (A B : Matrix n n ℂ) (Y : Matrix (n × m) (n × m) ℂ) :
    (controlledColumns A)ᴴ * (Y ⊗ₖ (1 : Matrix n n ℂ)) * controlledColumns B =
      schurWithAncilla (Aᴴ * B) Y := by
  rw [Matrix.mul_assoc]
  let Z : Matrix ((n × m) × n) (n × m) ℂ :=
    (Y ⊗ₖ (1 : Matrix n n ℂ)) * controlledColumns B
  have applyRight (i : (n × m) × n) (j : n × m) :
      Z i j =
        Y i.1 j * B i.2 j.1 := by
    simp [Z, Matrix.mul_apply, controlledColumns, Fintype.sum_prod_type,
      Matrix.one_apply, mul_ite, ite_mul]
  ext i j
  change (∑ x, star (controlledColumns A x i) * Z x j) =
    (Aᴴ * B) i.1 j.1 * Y i j
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ k : n × m, if k = i then
        ∑ e : n, star (A e i.1) * (Y i j * B e j.1) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k = i
      · subst k
        simp [controlledColumns, applyRight]
      · simp [controlledColumns, applyRight, h]
    _ = _ := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      ring

private theorem contraction_comp [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b]
    (A : Matrix b a ℂ) (B : Matrix c b ℂ)
    (hA : (1 - Aᴴ * A).PosSemidef) (hB : (1 - Bᴴ * B).PosSemidef) :
    (1 - (B * A)ᴴ * (B * A)).PosSemidef := by
  have h := hA.add (hB.conjTranspose_mul_mul_same A)
  convert h using 1
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

private theorem isometry_adjoint_contraction [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b]
    (A : Matrix b a ℂ) (hA : Aᴴ * A = 1) :
    (1 - (Aᴴ)ᴴ * Aᴴ).PosSemidef := by
  rw [Matrix.conjTranspose_conjTranspose]
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 - A * Aᴴ)
  have hself : (1 - A * Aᴴ)ᴴ = 1 - A * Aᴴ := by simp
  rw [hself] at h
  convert h using 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one]
  rw [show A * Aᴴ * (A * Aᴴ) = A * Aᴴ by
    calc
      _ = A * (Aᴴ * A) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = A * Aᴴ := by rw [hA, Matrix.mul_one]]
  abel

private theorem kronecker_identity_contraction [Fintype a] [DecidableEq a]
    (Y : Matrix a a ℂ) (hY : (1 - Yᴴ * Y).PosSemidef) :
    (1 - (Y ⊗ₖ (1 : Matrix n n ℂ))ᴴ * (Y ⊗ₖ (1 : Matrix n n ℂ))).PosSemidef := by
  have difference :
      1 - (Y ⊗ₖ (1 : Matrix n n ℂ))ᴴ * (Y ⊗ₖ (1 : Matrix n n ℂ)) =
        (1 - Yᴴ * Y) ⊗ₖ (1 : Matrix n n ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, one_mul, ← Matrix.one_kronecker_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply]
    ring
  rw [difference]
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  rw [hR, Matrix.star_eq_conjTranspose, ← show
    (R ⊗ₖ (1 : Matrix n n ℂ))ᴴ * (R ⊗ₖ (1 : Matrix n n ℂ)) =
      (Rᴴ * R) ⊗ₖ (1 : Matrix n n ℂ) by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, one_mul]]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem controlledGram_operator_contraction
    (A B : Matrix n n ℂ) (hA : ∀ i, (Aᴴ * A) i i = 1)
    (hB : ∀ i, (Bᴴ * B) i i = 1)
    (Y : Matrix (n × m) (n × m) ℂ) (hY : (1 - Yᴴ * Y).PosSemidef) :
    (1 - (schurWithAncilla (Aᴴ * B) Y)ᴴ *
      schurWithAncilla (Aᴴ * B) Y).PosSemidef := by
  let V := controlledColumns (m := m) A
  let W := controlledColumns (m := m) B
  have hV : Vᴴ * V = 1 := by simp [V, controlledColumns_gram, hA]
  have hW : Wᴴ * W = 1 := by simp [W, controlledColumns_gram, hB]
  have hWc : (1 - Wᴴ * W).PosSemidef := by rw [hW, sub_self]; exact .zero
  have hLift := kronecker_identity_contraction (n := n) Y hY
  have hVc := isometry_adjoint_contraction V hV
  have result := contraction_comp W (Vᴴ * (Y ⊗ₖ (1 : Matrix n n ℂ))) hWc
    (contraction_comp _ _ hLift hVc)
  have action : Vᴴ * (Y ⊗ₖ (1 : Matrix n n ℂ)) * W =
      schurWithAncilla (Aᴴ * B) Y := controlledColumns_compression A B Y
  rwa [action] at result

/-- A Gram symbol of unit vectors gives complete operator-norm contraction. -/
theorem schurWithAncilla_gram_operator_contraction
    (B : Matrix n n ℂ) (hB : ∀ i, (Bᴴ * B) i i = 1)
    (Y : Matrix (n × m) (n × m) ℂ) (hY : (1 - Yᴴ * Y).PosSemidef) :
    (1 - (schurWithAncilla (Bᴴ * B) Y)ᴴ *
      schurWithAncilla (Bᴴ * B) Y).PosSemidef :=
  controlledGram_operator_contraction B B hB hB Y hY

/-- Complete operator-norm contraction of the Schur multiplier of a unitary
matrix, stated by the positive semidefinite contraction criterion. -/
theorem schurWithAncilla_operator_contraction
    (H : Matrix n n ℂ) (hH : Hᴴ * H = 1)
    (Y : Matrix (n × m) (n × m) ℂ) (hY : (1 - Yᴴ * Y).PosSemidef) :
    (1 - (schurWithAncilla H Y)ᴴ * schurWithAncilla H Y).PosSemidef := by
  simpa using controlledGram_operator_contraction (1 : Matrix n n ℂ) H
    (by simp) (by simp [hH]) Y hY

/-- The entrywise conjugate symbol gives the same contraction, as needed
for the adjoint in trace/operator norm duality. -/
theorem schurWithAncilla_conjugate_operator_contraction
    (H : Matrix n n ℂ) (hH : Hᴴ * H = 1)
    (Y : Matrix (n × m) (n × m) ℂ) (hY : (1 - Yᴴ * Y).PosSemidef) :
    (1 - (schurWithAncilla (H.map star) Y)ᴴ *
      schurWithAncilla (H.map star) Y).PosSemidef := by
  apply schurWithAncilla_operator_contraction _ _ _ hY
  change (H.map (starRingEnd ℂ))ᴴ * H.map (starRingEnd ℂ) = 1
  rw [← Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl),
    ← Matrix.map_mul, hH]
  exact Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)

end FixedMarginal
