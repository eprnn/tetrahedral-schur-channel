import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The probabilistic part of the three-use tetrahedral bound. The marginal
second-moment and conditional SIC bounds are explicit inputs. -/

open scoped BigOperators

namespace FixedMarginal

/-- Quantitative Hellinger bound for a marginal on sixteen outcomes. -/
theorem thirdUse_marginal_affinity_le (p : Fin 16 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hcap : ∀ i, p i ≤ 1 / 4)
    (hmass : ∑ i, p i = 1)
    (hvariance : 1 / 144 ≤ ∑ i, (p i - 1 / 16) ^ 2) :
    (1 / 4 : ℝ) * (∑ i, Real.sqrt (p i)) ≤ 161 / 162 := by
  have hpoint (i : Fin 16) :
      (16 / 9 : ℝ) * (p i - 1 / 16) ^ 2 ≤ (Real.sqrt (p i) - 1 / 4) ^ 2 := by
    let x := Real.sqrt (p i)
    have hsq : x ^ 2 = p i := Real.sq_sqrt (hp i)
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hxh : x ≤ 1 / 2 := by nlinarith [hcap i]
    have hscale : (x + 1 / 4) ^ 2 ≤ 9 / 16 := by nlinarith
    have hfactor : (p i - 1 / 16) ^ 2 = (x - 1 / 4) ^ 2 * (x + 1 / 4) ^ 2 := by
      rw [← hsq]
      ring
    rw [hfactor]
    nlinarith [mul_le_mul_of_nonneg_left hscale (sq_nonneg (x - 1 / 4))]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 16))) => hpoint i)
  rw [← Finset.mul_sum] at hsum
  have hexpand :
      (∑ i, (Real.sqrt (p i) - 1 / 4) ^ 2) =
        2 - (1 / 2 : ℝ) * (∑ i, Real.sqrt (p i)) := by
    calc
      _ = ∑ i, (p i - (1 / 2 : ℝ) * Real.sqrt (p i) + 1 / 16) := by
        apply Finset.sum_congr rfl
        intro i _
        nlinarith [Real.sq_sqrt (hp i)]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass]
        norm_num
        ring
  rw [hexpand] at hsum
  linarith only [hvariance, hsum]

/-- For a normalized 16-by-4 table factored as marginal times conditional,
a bound on the conditional four-outcome affinities multiplies the marginal
affinity. Zero marginal rows may take any normalized conditional table. -/
theorem thirdUse_joint_affinity_le (p : Fin 16 → ℝ) (c : Fin 16 → Fin 4 → ℝ)
    (q : ℝ) (hq : 0 ≤ q)
    (hp : ∀ i, 0 ≤ p i) (hcap : ∀ i, p i ≤ 1 / 4)
    (hmass : ∑ i, p i = 1)
    (hvariance : 1 / 144 ≤ ∑ i, (p i - 1 / 16) ^ 2)
    (hroot : ∀ i, 0 < p i → (1 / 2 : ℝ) * (∑ j, Real.sqrt (c i j)) ≤ Real.sqrt q) :
    ((1 / 8 : ℝ) * ∑ i, ∑ j, Real.sqrt (p i * c i j)) ^ 2 ≤
      q * (161 / 162 : ℝ) ^ 2 := by
  have hrow (i : Fin 16) :
      (∑ j, Real.sqrt (p i * c i j)) ≤ Real.sqrt (p i) * (2 * Real.sqrt q) := by
    by_cases hi : 0 < p i
    · simp_rw [Real.sqrt_mul (hp i), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by linarith only [hroot i hi]) (Real.sqrt_nonneg _)
    · have hz : p i = 0 := le_antisymm (le_of_not_gt hi) (hp i)
      simp [hz]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 16))) => hrow i)
  rw [← Finset.sum_mul] at hsum
  have hmarg := thirdUse_marginal_affinity_le p hp hcap hmass hvariance
  have hmult := mul_le_mul_of_nonneg_right hmarg (Real.sqrt_nonneg q)
  have hupper :
      (1 / 8 : ℝ) * (∑ i, ∑ j, Real.sqrt (p i * c i j)) ≤ (161 / 162 : ℝ) * Real.sqrt q := by
    linarith only [hsum, hmult]
  have hnonneg : 0 ≤ (1 / 8 : ℝ) * (∑ i, ∑ j, Real.sqrt (p i * c i j)) := by
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)))
  calc
    _ ≤ ((161 / 162 : ℝ) * Real.sqrt q) ^ 2 := by
      nlinarith only [hupper, hnonneg, mul_nonneg (sub_nonneg.mpr hupper)
        (add_nonneg hnonneg (by positivity : 0 ≤ (161 / 162 : ℝ) * Real.sqrt q))]
    _ = _ := by rw [mul_pow, Real.sq_sqrt hq, mul_comm]

/-- Table form. The marginal is the row sum and the conditionals are
obtained by dividing by that sum only on nonzero rows. -/
theorem thirdUse_probability_table_affinity_le (a : Fin 16 → Fin 4 → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (ha : ∀ i j, 0 ≤ a i j)
    (hcap : ∀ i, (∑ j, a i j) ≤ 1 / 4)
    (hmass : (∑ i, ∑ j, a i j) = 1)
    (hvariance : 1 / 144 ≤ ∑ i, ((∑ j, a i j) - 1 / 16) ^ 2)
    (hroot : ∀ i, 0 < (∑ j, a i j) →
      (1 / 2 : ℝ) * (∑ j, Real.sqrt (a i j / (∑ l, a i l))) ≤ Real.sqrt q) :
    ((1 / 8 : ℝ) * ∑ i, ∑ j, Real.sqrt (a i j)) ^ 2 ≤
      q * (161 / 162 : ℝ) ^ 2 := by
  let p : Fin 16 → ℝ := fun i => ∑ j, a i j
  let c : Fin 16 → Fin 4 → ℝ := fun i j => a i j / p i
  have hp (i : Fin 16) : 0 ≤ p i := Finset.sum_nonneg (fun j _ => ha i j)
  have hfactor (i : Fin 16) (j : Fin 4) : p i * c i j = a i j := by
    by_cases hi : p i = 0
    · have hz : a i j = 0 := by
        apply le_antisymm _ (ha i j)
        calc
          a i j ≤ p i := Finset.single_le_sum (fun k _ => ha i k) (Finset.mem_univ j)
          _ = 0 := hi
      simp [hi, hz]
    · dsimp only [c]
      rw [mul_comm, div_mul_cancel₀ _ hi]
  have h := thirdUse_joint_affinity_le p c q hq hp hcap hmass hvariance hroot
  simpa only [hfactor] using h

/-- The resulting three-use diamond lower bound is strictly above the
two-use value for any positive one-use flat overlap q. -/
theorem thirdUse_strictly_exceeds_twoUse (q : ℝ) (hq : 0 < q) :
    2 * (1 - q) < 2 * (1 - q * (161 / 162 : ℝ) ^ 2) := by
  have h : q * (161 / 162 : ℝ) ^ 2 < q * 1 :=
    mul_lt_mul_of_pos_left (by norm_num) hq
  linarith only [h]

end FixedMarginal
