import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace FixedMarginal
namespace ThirdUseBracket

/-- The one-use flat phase overlap. -/
noncomputable def q : ℝ := (2 + Real.sqrt 3)/4

/-- Component-square calculation for the fourth-root GHZ table. -/
theorem fourth_root_overlap :
    (((6 + 5*Real.sqrt 3)/Real.sqrt 6)^2 + (Real.sqrt 3*(1 + Real.sqrt 3))^2)/64 =
      q - 3/128 := by
  have hs3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs6 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  rw [div_pow, hs6]
  have ht : (Real.sqrt 3*(1 + Real.sqrt 3))^2 = 12 + 6*Real.sqrt 3 := by
    rw [mul_pow, hs3]
    nlinarith only [hs3]
  rw [ht]
  unfold q
  nlinarith only [hs3]

theorem fourth_root_upper : 2*(1 - (q - 3/128)) = 67/64 - Real.sqrt 3/2 := by
  unfold q
  linarith

private theorem sqrt_three_bounds :
    (1732050807568877/10^15 : ℝ) < Real.sqrt 3 ∧
      Real.sqrt 3 < (1732050807568878/10^15 : ℝ) := by
  constructor
  · apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  · apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num

/-- Outward rounded numerical enclosure from the original affinity lower witness
and the explicit fourth-root GHZ upper competitor. -/
theorem outward_bracket :
    (1569408439454/10^13 : ℝ) < 2*(1 - q*(161/162)^2) ∧
    2*(1 - q*(161/162)^2) ≤ 67/64 - Real.sqrt 3/2 ∧
    67/64 - Real.sqrt 3/2 < (1808495962156/10^13 : ℝ) := by
  obtain ⟨hl, hu⟩ := sqrt_three_bounds
  unfold q
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [hl, hu]

noncomputable def largePopulation : ℝ := (1 + Real.sqrt (5/3))/16
noncomputable def smallPopulation : ℝ := (1 - largePopulation)/15
noncomputable def momentAffinity : ℝ := (Real.sqrt largePopulation + 15*Real.sqrt smallPopulation)/4

private theorem sqrt_five_thirds_bounds :
    (129099444873580562/10^17 : ℝ) < Real.sqrt (5/3) ∧
      Real.sqrt (5/3) < (129099444873580563/10^17 : ℝ) := by
  constructor
  · apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  · apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num

private theorem moment_affinity_bounds :
    (9908490698347959/10^16 : ℝ) < momentAffinity ∧
      momentAffinity < (9908490698347960/10^16 : ℝ) := by
  obtain ⟨hl, hu⟩ := sqrt_five_thirds_bounds
  have hHlo : (37840078362232265/10^17 : ℝ) < Real.sqrt largePopulation := by
    apply (Real.lt_sqrt (by norm_num)).2
    unfold largePopulation
    linarith only [hl]
  have hHhi : Real.sqrt largePopulation < (37840078362232266/10^17 : ℝ) := by
    apply (Real.sqrt_lt (by unfold largePopulation; linarith only [hl])
      (by norm_num)).2
    unfold largePopulation
    linarith only [hu]
  have hLlo : (23899969971445740/10^17 : ℝ) < Real.sqrt smallPopulation := by
    apply (Real.lt_sqrt (by norm_num)).2
    unfold smallPopulation largePopulation
    linarith only [hu]
  have hLhi : Real.sqrt smallPopulation < (23899969971445741/10^17 : ℝ) := by
    apply (Real.sqrt_lt (by unfold smallPopulation largePopulation; linarith only [hu])
      (by norm_num)).2
    unfold smallPopulation largePopulation
    linarith only [hl]
  unfold momentAffinity
  exact ⟨by linarith only [hHlo, hLlo], by linarith only [hHhi, hLhi]⟩

/-- Outward rounding for the refined moment-based lower radical. -/
theorem outward_refined_lower :
    (1679700724516/10^13 : ℝ) < 2*(1 - q*momentAffinity^2) ∧
      2*(1 - q*momentAffinity^2) < (1679700724517/10^13 : ℝ) := by
  obtain ⟨hslo, hshi⟩ := sqrt_three_bounds
  obtain ⟨hmlo, hmhi⟩ := moment_affinity_bounds
  let a : ℝ := 9908490698347959/10^16
  let b : ℝ := 9908490698347960/10^16
  let qlo : ℝ := (2 + 1732050807568877/10^15)/4
  let qhi : ℝ := (2 + 1732050807568878/10^15)/4
  have ha : 0 ≤ a := by dsimp [a]; norm_num
  have hM : 0 ≤ momentAffinity := ha.trans hmlo.le
  have hlo := pow_le_pow_left₀ ha hmlo.le 2
  have hhi := pow_le_pow_left₀ hM hmhi.le 2
  have hqlo : qlo ≤ q := by dsimp [qlo, q]; linarith only [hslo]
  have hqhi : q ≤ qhi := by dsimp [qhi, q]; linarith only [hshi]
  have hboundLo : qlo * a^2 ≤ q * momentAffinity^2 := by
    exact mul_le_mul hqlo hlo (sq_nonneg a) (by unfold q; linarith only [hslo])
  have hboundHi : q * momentAffinity^2 ≤ qhi * b^2 := by
    exact mul_le_mul hqhi hhi (sq_nonneg momentAffinity) (by dsimp [qhi]; norm_num)
  dsimp [qlo, qhi, a, b] at hboundLo hboundHi
  constructor
  · linarith only [hboundHi]
  · linarith only [hboundLo]

#print axioms fourth_root_overlap
#print axioms fourth_root_upper
#print axioms outward_bracket
#print axioms outward_refined_lower

end ThirdUseBracket
end FixedMarginal
