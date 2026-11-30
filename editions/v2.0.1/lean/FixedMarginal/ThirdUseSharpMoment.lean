import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace FixedMarginal

noncomputable def thirdUseSharpHigh : ℝ := (1 + Real.sqrt (5 / 3)) / 16
noncomputable def thirdUseSharpLow : ℝ := (1 - thirdUseSharpHigh) / 15
noncomputable def thirdUseSharpAffinity : ℝ :=
  (Real.sqrt thirdUseSharpHigh + 15 * Real.sqrt thirdUseSharpLow) / 4

private theorem radical_sq : (Real.sqrt (5 / 3)) ^ 2 = 5 / 3 :=
  Real.sq_sqrt (by norm_num)

private theorem high_pos : 0 < thirdUseSharpHigh := by
  unfold thirdUseSharpHigh
  positivity

private theorem low_pos : 0 < thirdUseSharpLow := by
  have hr : Real.sqrt (5 / 3) ≤ 2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : 0 ≤ (2 : ℝ))).mp
    rw [radical_sq]
    norm_num
  unfold thirdUseSharpLow thirdUseSharpHigh
  linarith

private theorem prototype_sum : thirdUseSharpHigh + 15 * thirdUseSharpLow = 1 := by
  unfold thirdUseSharpLow
  ring

private theorem prototype_variance :
    (thirdUseSharpHigh - 1 / 16) ^ 2 + 15 * (thirdUseSharpLow - 1 / 16) ^ 2 = 1 / 144 := by
  unfold thirdUseSharpLow thirdUseSharpHigh
  linear_combination radical_sq / 240

private theorem prototype_collision :
    thirdUseSharpHigh ^ 2 + 15 * thirdUseSharpLow ^ 2 = 5 / 72 := by
  linear_combination prototype_variance + prototype_sum / 8

private theorem centered_collision (p : Fin 16 → ℝ) (hm : ∑ i, p i = 1) :
    (∑ i, (p i - 1 / 16) ^ 2) = (∑ i, p i ^ 2) - 1 / 16 := by
  calc
    _ = ∑ i, (p i ^ 2 - (1 / 8 : ℝ) * p i + 1 / 256) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm]
      norm_num
      ring

private theorem coordinate_le_high (p : Fin 16 → ℝ) (hm : ∑ i, p i = 1)
    (hv : (∑ i, (p i - 1 / 16) ^ 2) = 1 / 144) (j : Fin 16) :
    p j ≤ thirdUseSharpHigh := by
  let d (i : Fin 16) := p i - (1 / 16 : ℝ)
  let s := (Finset.univ : Finset (Fin 16)).erase j
  have hs : ∑ i, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, hm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hsq : (∑ i, d i ^ 2) = 1 / 144 := hv
  have hdel : (∑ i ∈ s, d i) = -d j := by
    have e := Finset.sum_erase_add (Finset.univ : Finset (Fin 16)) d (Finset.mem_univ j)
    change (∑ i ∈ s, d i) + d j = ∑ i, d i at e
    linarith
  have hdelsq : (∑ i ∈ s, d i ^ 2) = 1 / 144 - d j ^ 2 := by
    have e := Finset.sum_erase_add (Finset.univ : Finset (Fin 16)) (fun i => d i ^ 2)
      (Finset.mem_univ j)
    change (∑ i ∈ s, d i ^ 2) + d j ^ 2 = ∑ i, d i ^ 2 at e
    linarith
  have hc : s.card = 15 := by simp [s]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) d
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, hc, hdel, hdelsq] at hcs
  have hsmall : (d j) ^ 2 ≤ (Real.sqrt (5 / 3) / 16) ^ 2 := by
    rw [div_pow, radical_sq]
    nlinarith only [hcs]
  have hu := (abs_le_of_sq_le_sq' hsmall (by positivity)).2
  unfold thirdUseSharpHigh
  dsimp [d] at hu
  linarith

private theorem sqrt_sum_majorant (p : Fin 16 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hcap : ∀ i, p i ≤ thirdUseSharpHigh) (hm : ∑ i, p i = 1)
    (hc : ∑ i, p i ^ 2 = 5 / 72) :
    (∑ i, Real.sqrt (p i)) ≤ Real.sqrt thirdUseSharpHigh + 15 * Real.sqrt thirdUseSharpLow := by
  let a := Real.sqrt thirdUseSharpLow
  let b := Real.sqrt thirdUseSharpHigh
  let c := 2 * a * (a + b) ^ 2
  let f (x : ℝ) := -x ^ 2 + (b ^ 2 + 2 * a * b + 3 * a ^ 2) * x +
    a ^ 2 * (b ^ 2 + 2 * a * b)
  have ha : 0 < a := Real.sqrt_pos.2 low_pos
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have haSq : a ^ 2 = thirdUseSharpLow := Real.sq_sqrt low_pos.le
  have hbSq : b ^ 2 = thirdUseSharpHigh := Real.sq_sqrt high_pos.le
  have hcpos : 0 < c := by dsimp [c]; positivity
  have fact (x : ℝ) :
      f (x ^ 2) - c * x = (x - a) ^ 2 * (b - x) * (x + b + 2 * a) := by
    dsimp [f, c]
    ring
  have hpoint (i : Fin 16) : c * Real.sqrt (p i) ≤ f (p i) := by
    have hx : Real.sqrt (p i) ≤ b := Real.sqrt_le_sqrt (hcap i)
    have hfac := fact (Real.sqrt (p i))
    rw [Real.sq_sqrt (hp i)] at hfac
    have hn : 0 ≤ (Real.sqrt (p i) - a) ^ 2 * (b - Real.sqrt (p i)) *
        (Real.sqrt (p i) + b + 2 * a) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx)) (by positivity)
    linarith only [hfac, hn]
  have hsum := Finset.sum_le_sum
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 16))) => hpoint i)
  rw [← Finset.mul_sum] at hsum
  have hnodes : f thirdUseSharpHigh + 15 * f thirdUseSharpLow = c * (b + 15 * a) := by
    have hfa := fact a
    have hfb := fact b
    rw [haSq] at hfa
    rw [hbSq] at hfb
    simp only [sub_self, zero_mul, mul_zero] at hfa hfb
    linarith only [hfa, hfb]
  have hsame : (∑ i, f (p i)) = f thirdUseSharpHigh + 15 * f thirdUseSharpLow := by
    dsimp only [f]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, hm, hc]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination prototype_collision -
      (b ^ 2 + 2 * a * b + 3 * a ^ 2) * prototype_sum
  rw [hsame, hnodes] at hsum
  exact (mul_le_mul_iff_right₀ hcpos).mp hsum

private theorem sqrt_uniform_upper (p : Fin 16 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hm : ∑ i, p i = 1) : (∑ i, Real.sqrt (p i)) ≤ 4 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 16))
    (fun _ => (1 : ℝ)) (fun i => Real.sqrt (p i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Real.sq_sqrt (hp _), hm] at hcs
  exact (abs_le_of_sq_le_sq' (by norm_num at hcs ⊢; exact hcs)
    (by norm_num : 0 ≤ (4 : ℝ))).2

private theorem sqrt_interpolate (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1 - t) * (1 / 4 : ℝ) + t * Real.sqrt x ≤ Real.sqrt ((1 - t) / 16 + t * x) := by
  have hu := sub_nonneg.mpr ht₁
  have hy : 0 ≤ (1 - t) / 16 + t * x := by positivity
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hy]
  have hform : (1 - t) / 16 + t * x -
      ((1 - t) * (1 / 4 : ℝ) + t * Real.sqrt x) ^ 2 =
      t * (1 - t) * (Real.sqrt x - 1 / 4) ^ 2 := by
    linear_combination -(t * (1 - t) + t ^ 2) * Real.sq_sqrt hx
  linarith only [hform, mul_nonneg (mul_nonneg ht hu) (sq_nonneg (Real.sqrt x - 1 / 4))]

/-- Sharp sixteen-outcome affinity bound at variance at least one over 144. -/
theorem thirdUse_sharp_marginal_affinity_le (p : Fin 16 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1)
    (hvariance : 1 / 144 ≤ ∑ i, (p i - 1 / 16) ^ 2) :
    (1 / 4 : ℝ) * (∑ i, Real.sqrt (p i)) ≤ thirdUseSharpAffinity := by
  let v : ℝ := ∑ i, (p i - 1 / 16) ^ 2
  have hv : 1 / 144 ≤ v := hvariance
  have hvpos : 0 < v := lt_of_lt_of_le (by norm_num) hv
  let t := Real.sqrt ((1 / 144 : ℝ) / v)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht₁ : t ≤ 1 := by
    have hc : (1 / 144 : ℝ) / v ≤ 1 := (div_le_one₀ hvpos).mpr hv
    simpa [t] using Real.sqrt_le_sqrt hc
  have ht_sq : t ^ 2 = (1 / 144 : ℝ) / v := Real.sq_sqrt (by positivity)
  let p' (i : Fin 16) := (1 - t) / 16 + t * p i
  have hp' (i : Fin 16) : 0 ≤ p' i := by
    dsimp [p']
    exact add_nonneg (div_nonneg (sub_nonneg.mpr ht₁) (by norm_num))
      (mul_nonneg ht (hp i))
  have hm' : ∑ i, p' i = 1 := by
    simp only [p', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hmass]
    norm_num
    ring
  have hv' : (∑ i, (p' i - 1 / 16) ^ 2) = 1 / 144 := by
    have hpoint (i : Fin 16) : (p' i - 1 / 16) ^ 2 = t ^ 2 * (p i - 1 / 16) ^ 2 := by
      dsimp [p']
      ring
    simp_rw [hpoint, ← Finset.mul_sum]
    change t ^ 2 * v = _
    rw [ht_sq, div_mul_cancel₀ _ hvpos.ne']
  have hc' := centered_collision p' hm'
  rw [hv'] at hc'
  have hcoll : (∑ i, p' i ^ 2) = 5 / 72 := by linarith only [hc']
  have hstep := Finset.sum_le_sum
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 16))) => sqrt_interpolate (p i) t (hp i) ht ht₁)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hstep
  have hu : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hmon : (∑ i, Real.sqrt (p i)) ≤ ∑ i, Real.sqrt (p' i) := by
    change _ ≤ ∑ i, Real.sqrt ((1 - t) / 16 + t * p i)
    nlinarith only [hstep, mul_le_mul_of_nonneg_left (sqrt_uniform_upper p hp hmass) hu]
  have hm := sqrt_sum_majorant p' hp' (coordinate_le_high p' hm' hv') hm' hcoll
  unfold thirdUseSharpAffinity
  linarith only [hmon, hm]

private theorem one_high_sum (j : Fin 16) (f : ℝ → ℝ) :
    (∑ i : Fin 16, f (if i = j then thirdUseSharpHigh else thirdUseSharpLow)) =
      f thirdUseSharpHigh + 15 * f thirdUseSharpLow := by
  have h (i : Fin 16) :
      f (if i = j then thirdUseSharpHigh else thirdUseSharpLow) =
        f thirdUseSharpLow + (if i = j then f thirdUseSharpHigh - f thirdUseSharpLow else 0) := by
    by_cases hi : i = j <;> simp [hi]
  simp_rw [h, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- A one-high, fifteen-low classical distribution attains the affinity bound. -/
theorem thirdUse_sharp_marginal_attainment :
    ∃ p : Fin 16 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∑ i, (p i - 1 / 16) ^ 2) = 1 / 144 ∧
      (1 / 4 : ℝ) * (∑ i, Real.sqrt (p i)) = thirdUseSharpAffinity := by
  let p (i : Fin 16) : ℝ := if i = 0 then thirdUseSharpHigh else thirdUseSharpLow
  refine ⟨p, fun i => ?_, ?_, ?_, ?_⟩
  · dsimp [p]
    split
    · exact high_pos.le
    · exact low_pos.le
  · exact (one_high_sum 0 id).trans prototype_sum
  · exact (one_high_sum 0 (fun x => (x - 1 / 16) ^ 2)).trans prototype_variance
  · unfold thirdUseSharpAffinity
    rw [show (∑ i, Real.sqrt (p i)) = _ from one_high_sum 0 Real.sqrt]
    ring

/-- The sharp constant is positive, so the joint affinity bound can be squared. -/
theorem thirdUseSharpAffinity_nonneg : 0 ≤ thirdUseSharpAffinity := by
  unfold thirdUseSharpAffinity
  positivity

/-- Conditional four-outcome affinity multiplies the sharp marginal bound. -/
theorem thirdUse_sharp_probability_table_affinity_le (a : Fin 16 → Fin 4 → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (ha : ∀ i j, 0 ≤ a i j)
    (hmass : (∑ i, ∑ j, a i j) = 1)
    (hvariance : 1 / 144 ≤ ∑ i, ((∑ j, a i j) - 1 / 16) ^ 2)
    (hroot : ∀ i, 0 < (∑ j, a i j) →
      (1 / 2 : ℝ) * (∑ j, Real.sqrt (a i j / (∑ l, a i l))) ≤ Real.sqrt q) :
    ((1 / 8 : ℝ) * ∑ i, ∑ j, Real.sqrt (a i j)) ^ 2 ≤
      q * thirdUseSharpAffinity ^ 2 := by
  let p : Fin 16 → ℝ := fun i => ∑ j, a i j
  have hp (i : Fin 16) : 0 ≤ p i := Finset.sum_nonneg (fun j _ => ha i j)
  have hrow (i : Fin 16) :
      (∑ j, Real.sqrt (a i j)) ≤ Real.sqrt (p i) * (2 * Real.sqrt q) := by
    by_cases hi : 0 < p i
    · have hf (j : Fin 4) : a i j = p i * (a i j / p i) := by
        rw [mul_comm, div_mul_cancel₀ _ hi.ne']
      have hc := hroot i hi
      calc
        _ = ∑ j, Real.sqrt (p i * (a i j / p i)) :=
          Finset.sum_congr rfl (fun j _ => congrArg Real.sqrt (hf j))
        _ = Real.sqrt (p i) * (∑ j, Real.sqrt (a i j / p i)) := by
          simp_rw [Real.sqrt_mul (hp i), ← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hc]) (Real.sqrt_nonneg _)
    · have hz : p i = 0 := le_antisymm (le_of_not_gt hi) (hp i)
      have ha0 (j : Fin 4) : a i j = 0 := by
        apply le_antisymm _ (ha i j)
        calc
          a i j ≤ p i := Finset.single_le_sum (fun k _ => ha i k) (Finset.mem_univ j)
          _ = 0 := hz
      simp [ha0, hz]
  have hs := Finset.sum_le_sum
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 16))) => hrow i)
  rw [← Finset.sum_mul] at hs
  have hm := thirdUse_sharp_marginal_affinity_le p hp hmass hvariance
  have hmult := mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg q)
  have hupper : (1 / 8 : ℝ) * (∑ i, ∑ j, Real.sqrt (a i j)) ≤
      thirdUseSharpAffinity * Real.sqrt q := by linarith only [hs, hmult]
  have hn : 0 ≤ (1 / 8 : ℝ) * (∑ i, ∑ j, Real.sqrt (a i j)) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)))
  calc
    _ ≤ (thirdUseSharpAffinity * Real.sqrt q) ^ 2 := pow_le_pow_left₀ hn hupper 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hq, mul_comm]

end FixedMarginal
