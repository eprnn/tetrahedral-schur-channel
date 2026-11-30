import FixedMarginal.FrameMoments
import FixedMarginal.Moments
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.NormNum

open scoped BigOperators Matrix ComplexConjugate

namespace FixedMarginal

/-- A bound on the sum of output magnitudes of a frame gives a dual bound on its
adjoint applied to any vector in the closed unit polydisc. -/
theorem adjoint_polydisc_normSq_le {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℂ) (z : m → ℂ) (bound : ℝ)
    (hz : ∀ i, ‖z i‖ ≤ 1)
    (hW : ∀ ψ : n → ℂ, (∑ j, Complex.normSq (ψ j)) = 1 →
      (∑ i, ‖(W *ᵥ ψ) i‖) ≤ bound) :
    (∑ j, Complex.normSq ((Wᴴ *ᵥ z) j)) ≤ bound ^ 2 := by
  let g : n → ℂ := Wᴴ *ᵥ z
  let q : ℝ := ∑ j, Complex.normSq (g j)
  have hq : 0 ≤ q := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (g j)
  change q ≤ bound ^ 2
  by_cases hqzero : q = 0
  · rw [hqzero]
    exact sq_nonneg _
  let s : ℝ := Real.sqrt q
  have hs : 0 < s := Real.sqrt_pos.2 (lt_of_le_of_ne hq (Ne.symm hqzero))
  have hsSq : s ^ 2 = q := Real.sq_sqrt hq
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsNormSq : Complex.normSq (s : ℂ) = q := by
    rw [Complex.normSq_ofReal, ← pow_two, hsSq]
  let ψ (j : n) : ℂ := g j / (s : ℂ)
  have hψ : (∑ j, Complex.normSq (ψ j)) = 1 := by
    simp only [ψ, Complex.normSq_div, hsNormSq]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hqzero
  have hdual : star z ⬝ᵥ (W *ᵥ ψ) = (s : ℂ) := by
    rw [Matrix.dotProduct_mulVec]
    have adjoint : star z ᵥ* W = star g := by
      simpa [g] using (Matrix.star_mulVec Wᴴ z).symm
    rw [adjoint]
    calc
      star g ⬝ᵥ ψ = (∑ j, (Complex.normSq (g j) : ℂ)) / (s : ℂ) := by
        rw [dotProduct, div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        simp only [ψ, Pi.star_apply, div_eq_mul_inv, ← mul_assoc]
        rw [mul_comm (star (g j)) (g j), ← Complex.mul_conj]
        rfl
      _ = (q : ℂ) / (s : ℂ) := by rw [Complex.ofReal_sum]
      _ = (s : ℂ) := by
        apply (div_eq_iff hsC).2
        have hmul : q = s * s := by rw [← sq, hsSq]
        exact_mod_cast hmul
  have hsle : s ≤ bound := by
    calc
      s = ‖(s : ℂ)‖ := by simp [Complex.norm_real, abs_of_nonneg hs.le]
      _ = ‖star z ⬝ᵥ (W *ᵥ ψ)‖ := by rw [hdual]
      _ ≤ ∑ i, ‖star z i * (W *ᵥ ψ) i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖(W *ᵥ ψ) i‖ := by
        apply Finset.sum_le_sum
        intro i _
        calc
          ‖star z i * (W *ᵥ ψ) i‖ = ‖z i‖ * ‖(W *ᵥ ψ) i‖ := by
            simp [Pi.star_apply]
          _ ≤ ‖(W *ᵥ ψ) i‖ := by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (hz i) (norm_nonneg ((W *ᵥ ψ) i))
      _ ≤ bound := hW ψ hψ
  rw [← hsSq]
  exact pow_le_pow_left₀ hs.le hsle 2

/-- Four frame populations with the tetrahedral moments give the sharp
unit-polydisc bound in intervention coordinates. -/
theorem tetrahedral_frame_bound (W : Matrix (Fin 4) (Fin 2) ℂ)
    (hhalf : ∀ ψ : Fin 2 → ℂ, (∑ j, Complex.normSq (ψ j)) = 1 →
      ∀ i, Complex.normSq ((W *ᵥ ψ) i) ≤ 1 / 2)
    (hsum : ∀ ψ : Fin 2 → ℂ, (∑ j, Complex.normSq (ψ j)) = 1 →
      (∑ i, Complex.normSq ((W *ᵥ ψ) i)) = 1)
    (hsquares : ∀ ψ : Fin 2 → ℂ, (∑ j, Complex.normSq (ψ j)) = 1 →
      (∑ i, Complex.normSq ((W *ᵥ ψ) i) ^ 2) = 1 / 3)
    (z : Fin 4 → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    (∑ j, Complex.normSq ((Wᴴ *ᵥ z) j)) ≤ 2 + Real.sqrt 3 := by
  have bound := adjoint_polydisc_normSq_le W z (Real.sqrt (2 + Real.sqrt 3)) hz ?_
  · rwa [Real.sq_sqrt (by positivity : 0 ≤ 2 + Real.sqrt 3)] at bound
  · intro ψ hψ
    let p (i : Fin 4) : ℝ := Complex.normSq ((W *ᵥ ψ) i)
    have hp (i : Fin 4) : 0 ≤ p i ∧ p i ≤ 1 / 2 :=
      ⟨Complex.normSq_nonneg _, hhalf ψ hψ i⟩
    have hs : p 0 + p 1 + p 2 + p 3 = 1 := by
      simpa only [Fin.sum_univ_four] using hsum ψ hψ
    have hsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 / 3 := by
      simpa only [Fin.sum_univ_four] using hsquares ψ hψ
    simpa only [Fin.sum_univ_four, Complex.norm_def] using
      tetrahedral_sqrt_sum_le (p 0) (p 1) (p 2) (p 3)
        (hp 0) (hp 1) (hp 2) (hp 3) hs hsq

/-- The exported tetrahedral frame gives the bound for the published Gram matrix. -/
theorem tetraW_polydisc_normSq_le (z : Fin 4 → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    (∑ j, Complex.normSq ((tetraWᴴ *ᵥ z) j)) ≤ 2 + Real.sqrt 3 :=
  tetrahedral_frame_bound tetraW tetraPopulation_le_half tetraPopulation_sum
    tetraPopulation_sum_sq z hz

/-- In particular the bound holds on the phase vectors. -/
theorem tetraW_flat_normSq_le (z : Fin 4 → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (∑ j, Complex.normSq ((tetraWᴴ *ᵥ z) j)) ≤ 2 + Real.sqrt 3 :=
  tetraW_polydisc_normSq_le z fun i => (hz i).le

/-- The same bound in the norm-squared convention used for the polydisc theorem. -/
theorem tetraW_flat_norm_sq_le (z : Fin 4 → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (∑ j, ‖(tetraWᴴ *ᵥ z) j‖ ^ 2) ≤ 2 + Real.sqrt 3 := by
  simpa only [Complex.sq_norm] using tetraW_flat_normSq_le z hz

end FixedMarginal
