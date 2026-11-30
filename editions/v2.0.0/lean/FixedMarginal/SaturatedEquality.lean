import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace FixedMarginal.SaturatedEquality

open scoped BigOperators

abbrev Sector := Fin 3 → Fin 2

def ppp : Sector := fun _ => 0
def qqq : Sector := fun _ => 1

/-- Signed mass in the P half of the cube at site `i`. -/
def contrast (x : Sector → ℝ) (i : Fin 3) : ℝ :=
  ∑ s, if s i = 0 then x s else 0

/-- A balanced difference attaining three simultaneous marginal bounds has
surplus only at PPP and deficit only at QQQ. -/
theorem three_contrasts_saturate (x : Sector → ℝ) (δ : ℝ)
    (hbal : ∑ s, x s = 0) (hcontrast : ∀ i, δ ≤ contrast x i)
    (hnorm : ∑ s, |x s| ≤ 2 * δ) :
    (∀ i, contrast x i = δ) ∧
      ∀ s, x s = if s = ppp then δ else if s = qqq then -δ else 0 := by
  let g (i : Fin 3) (s : Sector) := if s i = 0 then x s else -x s
  have hg i : ∑ s, g i s = 2 * contrast x i := by
    have hpoint (s : Sector) : g i s = 2 * (if s i = 0 then x s else 0) - x s := by
      dsimp [g]
      split <;> linarith
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hbal, sub_zero]
    rfl
  have hle (i : Fin 3) (s : Sector) : g i s ≤ |x s| := by
    dsimp [g]
    split
    · exact le_abs_self _
    · exact neg_le_abs _
  have hc (i : Fin 3) : contrast x i = δ := by
    have hsum := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hle i s)
    rw [hg] at hsum
    linarith [hcontrast i]
  have hpoint (i : Fin 3) (s : Sector) : g i s = |x s| := by
    have hnonneg (a : Sector) : 0 ≤ |x a| - g i a := sub_nonneg.mpr (hle i a)
    have hbound := Finset.single_le_sum (fun a (_ : a ∈ Finset.univ) => hnonneg a)
      (Finset.mem_univ s)
    rw [Finset.sum_sub_distrib, hg, hc] at hbound
    linarith [hle i s]
  have hpos (s : Sector) (hs : 0 < x s) : s = ppp := by
    funext i
    by_contra hi
    have h := hpoint i s
    have hi' : s i ≠ 0 := hi
    simp [g, hi', abs_of_pos hs] at h
    linarith
  have hneg (s : Sector) (hs : x s < 0) : s = qqq := by
    funext i
    have hi : s i ≠ 0 := by
      intro hi
      have h := hpoint i s
      simp [g, hi, abs_of_neg hs] at h
      linarith
    change s i = 1
    omega
  have hzero (s : Sector) (hp : s ≠ ppp) (hq : s ≠ qqq) : x s = 0 := by
    have h₁ : ¬ 0 < x s := fun hs => hp (hpos s hs)
    have h₂ : ¬ x s < 0 := fun hs => hq (hneg s hs)
    linarith
  have hend : ppp ≠ qqq := by
    intro h
    have h0 := congrFun h 0
    change (0 : Fin 2) = 1 at h0
    omega
  have hp : x ppp = δ := by
    have hsingle : contrast x 0 = x ppp := by
      unfold contrast
      rw [Finset.sum_eq_single ppp]
      · rfl
      · intro s _ hs
        by_cases hq : s = qqq
        · subst s
          rfl
        · simp [hzero s hs hq]
      · simp
    rw [← hsingle, hc]
  have hq : x qqq = -δ := by
    have hsingle : (∑ s, if s = ppp then (0 : ℝ) else x s) = x qqq := by
      rw [Finset.sum_eq_single qqq]
      · simp [Ne.symm hend]
      · intro s _ hs
        by_cases ht : s = ppp
        · simp [ht]
        · simp [ht, hzero s ht hs]
      · simp
    have hparts : (∑ s, ((if s = ppp then x s else 0) +
        (if s = ppp then (0 : ℝ) else x s))) = ∑ s, x s := by
      apply Finset.sum_congr rfl
      intro s _
      split <;> simp_all
    rw [Finset.sum_add_distrib, hsingle] at hparts
    have hs : (∑ s, if s = ppp then x s else 0) = x ppp := by simp
    linarith
  refine ⟨hc, fun s => ?_⟩
  by_cases hs : s = ppp
  · subst s
    simpa using hp
  by_cases ht : s = qqq
  · subst s
    simpa [Ne.symm hend] using hq
  simp [hs, ht, hzero s hs ht]

/-- If the weighted sum of nonnegative slacks vanishes, every row of
positive weight has zero slack. -/
theorem row_saturates {R : Type*} [Fintype R] (w slack : R → ℝ)
    (hw : ∀ r, 0 ≤ w r) (hs : ∀ r, 0 ≤ slack r)
    (h : ∑ r, w r * slack r = 0) (r : R) (hr : 0 < w r) : slack r = 0 := by
  have hle := Finset.single_le_sum
    (fun a (_ : a ∈ Finset.univ) => mul_nonneg (hw a) (hs a)) (Finset.mem_univ r)
  rw [h] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_right hle hr) (hs r)

/-- A finite convex average attaining a common upper bound uses only
positive-weight rows that attain that bound. -/
theorem row_eq_of_average_eq {R : Type*} [Fintype R] (w value : R → ℝ) (cap : ℝ)
    (hw : ∀ r, 0 ≤ w r) (hnorm : ∑ r, w r = 1) (hcap : ∀ r, value r ≤ cap)
    (haverage : ∑ r, w r * value r = cap) (r : R) (hr : 0 < w r) :
    value r = cap := by
  have hslack : ∑ a, w a * (cap - value a) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm, one_mul, haverage, sub_self]
  have hs := row_saturates w (fun a => cap - value a) hw
    (fun a => sub_nonneg.mpr (hcap a)) hslack r hr
  exact (sub_eq_zero.mp hs).symm

end FixedMarginal.SaturatedEquality
