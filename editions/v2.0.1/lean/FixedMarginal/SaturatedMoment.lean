import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace FixedMarginal

/-- The third joint cumulant when the three first moments are all q. -/
def saturatedCumulant (q pairSum triple : ℝ) : ℝ :=
  triple - q * pairSum + 2 * q ^ 3

/-- A factorized 1|2 cut has zero cumulant whenever all first moments are q.
Here p is the joint probability on the two-site side of that cut. -/
theorem saturatedCumulant_factor (q p : ℝ) :
    saturatedCumulant q (p + q ^ 2 + q ^ 2) (q * p) = 0 := by
  unfold saturatedCumulant
  ring

/-- The candidate equality distribution subtracts δ at PPP and adds it
at QQQ. Its pair and triple moments give the stated third cumulant. -/
theorem saturatedCumulant_candidate (r δ : ℝ) (hr : r ^ 2 = 3) :
    let q := (2 + r) / 4
    let a := q + δ
    saturatedCumulant q (3 * (a ^ 2 - δ)) (a ^ 3 - δ) =
      δ * (δ ^ 2 - 13 / 16) := by
  dsimp [saturatedCumulant]
  linear_combination (-3 * δ / 16) * hr

/-- A linear functional of the pair sum and the triple probability after
fixing the first moments at q. -/
noncomputable def saturatedMoment (r pairSum triple : ℝ) : ℝ :=
  saturatedCumulant ((2 + r) / 4) pairSum triple +
    (5 * r / 36) * (pairSum - 3 * ((2 + r) / 4) ^ 2)

/-- Reduction of the separating functional to integer phase-table energies.
The first moments use the common one-site energy 96 and norm square 64.
The inputs e₂ and e₃ are respectively the sum of the three two-site
energies and the three-site energy in the tetrahedral numerator. -/
theorem saturatedMoment_energy (r e₂ e₃ : ℝ) (hr : r ^ 2 = 3) :
    saturatedMoment r
      ((192 + 192 * r + e₂ / 3) / 256)
      ((64 + 96 * r + e₂ / 3 + e₃ * r / 9) / 512) =
      r * (3 * e₃ + 216 - 2 * e₂) / 13824 := by
  unfold saturatedMoment saturatedCumulant
  linear_combination (r / 192) * hr

/-- Each of the three energy classes satisfies the integer inequality.
Exhaustiveness of the phase-table classification is a separate premise. -/
theorem saturatedEnergy_separator (e₂ e₃ : ℝ)
    (hc : (e₂ = 432 ∧ e₃ = 216) ∨ (e₂ = 480 ∧ e₃ = 288) ∨
      (e₂ = 540 ∧ e₃ = 288)) : 2 * e₂ ≤ 3 * e₃ + 216 := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- The candidate violates the separator on the full positive-defect
interval. The loose bounds δ ≤ 1/8 and r ≤ 2 already suffice. -/
theorem saturatedMoment_candidate_neg (r δ : ℝ) (hr : r ^ 2 = 3)
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 8) (hrmax : r ≤ 2) :
    let q := (2 + r) / 4
    let a := q + δ
    saturatedMoment r (3 * (a ^ 2 - δ)) (a ^ 3 - δ) < 0 := by
  dsimp only
  unfold saturatedMoment
  rw [saturatedCumulant_candidate r δ hr]
  have hf :
      δ * (δ ^ 2 - 13 / 16) +
        (5 * r / 36) * (3 * (((2 + r) / 4 + δ) ^ 2 - δ) - 3 * ((2 + r) / 4) ^ 2) =
      δ * (δ ^ 2 + 5 * r * δ / 12 - 3 / 16) := by
    linear_combination (5 * δ / 24) * hr
  rw [hf]
  apply mul_neg_of_pos_of_neg hδ
  have h1 : δ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ hδ.le hδmax 2
  have h2 : r * δ ≤ (2 : ℝ) * (1 / 8) :=
    (mul_le_mul_of_nonneg_right hrmax hδ.le).trans
      (mul_le_mul_of_nonneg_left hδmax (by norm_num))
  linarith

end FixedMarginal
