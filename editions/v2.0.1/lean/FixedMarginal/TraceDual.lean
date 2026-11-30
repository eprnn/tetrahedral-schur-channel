import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-! The dual operator-ball definition of the nuclear norm and its transfer
law, on all complex matrices of arbitrary finite size. -/

namespace FixedMarginal.TraceDual

open Matrix Complex
open scoped BigOperators ComplexOrder Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

def IsContraction (Y : Matrix n n ℂ) : Prop :=
  (1 - Yᴴ * Y).PosSemidef

noncomputable def tracePair (Y X : Matrix n n ℂ) : ℝ :=
  (Matrix.trace (Yᴴ * X)).re

def pairings (X : Matrix n n ℂ) : Set ℝ :=
  { y | ∃ Y : Matrix n n ℂ, IsContraction Y ∧ tracePair Y X = y }

noncomputable def nuclearNorm (X : Matrix n n ℂ) : ℝ :=
  sSup (pairings X)

theorem zero_contraction : IsContraction (0 : Matrix n n ℂ) := by
  unfold IsContraction
  simpa using (Matrix.PosSemidef.one : (1 : Matrix n n ℂ).PosSemidef)

theorem one_contraction : IsContraction (1 : Matrix n n ℂ) := by
  unfold IsContraction
  simpa using (Matrix.PosSemidef.zero : (0 : Matrix n n ℂ).PosSemidef)

omit [DecidableEq n] in
theorem tracePair_entries (Y X : Matrix n n ℂ) :
    tracePair Y X = ∑ i, ∑ j, ((star (Y i j)) * X i j).re := by
  unfold tracePair
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]

theorem contraction_entry_norm_le_one {Y : Matrix n n ℂ} (hY : IsContraction Y)
    (i j : n) : ‖Y i j‖ ≤ 1 := by
  have h := hY.re_dotProduct_nonneg (Pi.single j 1)
  have hdiag : 0 ≤ ((1 - Yᴴ * Y) j j).re := by
    simpa only [mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct, one_mul,
      col_apply] using h
  have hsum : (∑ k, Complex.normSq (Y k j)) ≤ 1 := by
    simpa [Matrix.mul_apply, ← Complex.normSq_eq_conj_mul_self, sub_nonneg] using hdiag
  have hi : Complex.normSq (Y i j) ≤ ∑ k, Complex.normSq (Y k j) :=
    Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (Y k j)) (Finset.mem_univ i)
  rw [Complex.normSq_eq_norm_sq] at hi
  nlinarith [norm_nonneg (Y i j)]

theorem pairings_nonempty (X : Matrix n n ℂ) : (pairings X).Nonempty := by
  exact ⟨0, 0, zero_contraction, by simp [tracePair]⟩

theorem pairings_bddAbove (X : Matrix n n ℂ) : BddAbove (pairings X) := by
  refine ⟨∑ i, ∑ j, ‖X i j‖, ?_⟩
  rintro y ⟨Y, hY, rfl⟩
  rw [tracePair_entries]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  calc
    _ ≤ ‖star (Y i j) * X i j‖ := Complex.re_le_norm _
    _ = ‖Y i j‖ * ‖X i j‖ := by rw [norm_mul, norm_star]
    _ ≤ ‖X i j‖ := mul_le_of_le_one_left (norm_nonneg _) (contraction_entry_norm_le_one hY i j)

theorem tracePair_le_nuclearNorm {Y X : Matrix n n ℂ} (hY : IsContraction Y) :
    tracePair Y X ≤ nuclearNorm X :=
  le_csSup (pairings_bddAbove X) ⟨Y, hY, rfl⟩

theorem nuclearNorm_le {X : Matrix n n ℂ} {a : ℝ}
    (h : ∀ Y, IsContraction Y → tracePair Y X ≤ a) : nuclearNorm X ≤ a := by
  apply csSup_le (pairings_nonempty X)
  rintro _ ⟨Y, hY, rfl⟩
  exact h Y hY

theorem nuclearNorm_nonneg (X : Matrix n n ℂ) : 0 ≤ nuclearNorm X := by
  simpa [tracePair] using tracePair_le_nuclearNorm (X := X) zero_contraction

theorem nuclearNorm_zero : nuclearNorm (0 : Matrix n n ℂ) = 0 := by
  apply le_antisymm _ (nuclearNorm_nonneg _)
  apply nuclearNorm_le
  intro Y _
  simp [tracePair]

omit [DecidableEq n] in
theorem tracePair_real_smul (r : ℝ) (Y X : Matrix n n ℂ) :
    tracePair Y (r • X) = r * tracePair Y X := by
  simp only [tracePair_entries, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, mul_comm (star (Y i j)), mul_assoc, Complex.mul_re]
  simp

theorem nuclearNorm_real_smul (r : ℝ) (hr : 0 ≤ r) (X : Matrix n n ℂ) :
    nuclearNorm (r • X) = r * nuclearNorm X := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simp [nuclearNorm_zero]
  apply le_antisymm
  · apply nuclearNorm_le
    intro Y hY
    rw [tracePair_real_smul]
    exact mul_le_mul_of_nonneg_left (tracePair_le_nuclearNorm hY) h.le
  · rw [mul_comm, ← le_div_iff₀ h]
    apply nuclearNorm_le
    intro Y hY
    rw [le_div_iff₀ h, mul_comm, ← tracePair_real_smul]
    exact tracePair_le_nuclearNorm hY

omit [DecidableEq n] in
theorem tracePair_add (Y X Z : Matrix n n ℂ) :
    tracePair Y (X + Z) = tracePair Y X + tracePair Y Z := by
  simp [tracePair, Matrix.mul_add]

theorem nuclearNorm_add_le (X Z : Matrix n n ℂ) :
    nuclearNorm (X + Z) ≤ nuclearNorm X + nuclearNorm Z := by
  apply nuclearNorm_le
  intro Y hY
  rw [tracePair_add]
  exact add_le_add (tracePair_le_nuclearNorm hY) (tracePair_le_nuclearNorm hY)

theorem single_contraction (i j : n) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    IsContraction (Matrix.single i j z) := by
  unfold IsContraction
  rw [Matrix.conjTranspose_single, Matrix.single_mul_single_same, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self]
  have eq_diagonal : (1 : Matrix n n ℂ) - Matrix.single j j (Complex.normSq z : ℂ) =
      Matrix.diagonal (fun k => if k = j then (1 - Complex.normSq z : ℂ) else 1) := by
    ext a b
    by_cases hab : a = b
    · subst b
      by_cases haj : a = j <;> simp [Matrix.single, haj, Ne.symm, eq_comm]
    · simp [Matrix.single, hab, eq_comm]
      aesop
  rw [eq_diagonal]
  apply Matrix.PosSemidef.diagonal
  intro k
  change (0 : ℂ) ≤ if k = j then (1 - Complex.normSq z : ℂ) else 1
  by_cases hk : k = j
  · rw [if_pos hk, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.zero_le_real,
      sub_nonneg, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  · simp [hk]

theorem tracePair_single (i j : n) (z : ℂ) (X : Matrix n n ℂ) :
    tracePair (Matrix.single i j z) X = (star z * X i j).re := by
  rw [tracePair_entries]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.single]
    · intro b _ hb
      simp [Matrix.single, Ne.symm hb]
    · simp
  · intro a _ ha
    simp [Matrix.single, Ne.symm ha]
  · simp

theorem entry_norm_le_nuclearNorm (X : Matrix n n ℂ) (i j : n) :
    ‖X i j‖ ≤ nuclearNorm X := by
  by_cases h : X i j = 0
  · simpa [h] using nuclearNorm_nonneg X
  have hn : 0 < ‖X i j‖ := norm_pos_iff.mpr h
  let z := X i j / (‖X i j‖ : ℂ)
  have hz : ‖z‖ = 1 := by
    simp [z, hn.ne']
  have hY := tracePair_le_nuclearNorm (X := X) (single_contraction i j z hz.le)
  rw [tracePair_single] at hY
  have hs : (star z * X i j).re = ‖X i j‖ := by
    simp only [z, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
      ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_div, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, pow_two]
    field_simp
  exact hs ▸ hY

theorem nuclearNorm_eq_zero_iff (X : Matrix n n ℂ) : nuclearNorm X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    apply norm_eq_zero.mp
    exact le_antisymm (h ▸ entry_norm_le_nuclearNorm X i j) (norm_nonneg _)
  · rintro rfl
    exact nuclearNorm_zero

/-- A pairing adjoint preserving the operator unit ball gives a contraction
    for the nuclear norm. The matrix index can include any finite ancilla. -/
theorem nuclearNorm_transfer
    (L Lstar : Matrix n n ℂ → Matrix n n ℂ)
    (hadjoint : ∀ Y X, tracePair Y (L X) = tracePair (Lstar Y) X)
    (hball : ∀ Y, IsContraction Y → IsContraction (Lstar Y))
    (X : Matrix n n ℂ) : nuclearNorm (L X) ≤ nuclearNorm X := by
  apply nuclearNorm_le
  intro Y hY
  rw [hadjoint]
  exact tracePair_le_nuclearNorm (hball Y hY)

/-- Complex Schur multiplication; the parameter may be indexed by a product. -/
def schur (H X : Matrix n n ℂ) : Matrix n n ℂ :=
  fun i j => H i j * X i j

omit [DecidableEq n] in
theorem schur_tracePair (H Y X : Matrix n n ℂ) :
    tracePair Y (schur H X) = tracePair (schur (H.map star) Y) X := by
  rw [tracePair_entries, tracePair_entries]
  simp [schur, mul_comm, mul_left_comm, mul_assoc]

theorem nuclearNorm_schur_le (H X : Matrix n n ℂ)
    (hball : ∀ Y, IsContraction Y → IsContraction (schur (H.map star) Y)) :
    nuclearNorm (schur H X) ≤ nuclearNorm X :=
  nuclearNorm_transfer (schur H) (schur (H.map star)) (schur_tracePair H) hball X

end FixedMarginal.TraceDual
