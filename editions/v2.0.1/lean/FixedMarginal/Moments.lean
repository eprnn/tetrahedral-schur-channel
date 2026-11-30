import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FixedMarginal

/-- The coefficients of the quadratic majorant after clearing a positive denominator. -/
private def sqrtMajorant (a b p : ℝ) : ℝ :=
  -p ^ 2 + (b ^ 2 + 2 * a * b + 3 * a ^ 2) * p + a ^ 2 * (b ^ 2 + 2 * a * b)

private theorem sqrtMajorant_factor (a b y : ℝ) :
    sqrtMajorant a b (y ^ 2) - (2 * a * (a + b) ^ 2) * y =
      (y - a) ^ 2 * (b - y) * (y + b + 2 * a) := by
  unfold sqrtMajorant
  ring

/-- The quadratic dominates the square root below the right interpolation node. -/
private theorem sqrtMajorant_le (a b p : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hpb : Real.sqrt p ≤ b) :
    (2 * a * (a + b) ^ 2) * Real.sqrt p ≤ sqrtMajorant a b p := by
  have hb : 0 ≤ b := le_trans (Real.sqrt_nonneg p) hpb
  have hgap : 0 ≤ (Real.sqrt p - a) ^ 2 * (b - Real.sqrt p) *
      (Real.sqrt p + b + 2 * a) := by
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hpb)) (by positivity)
  have hfactor := sqrtMajorant_factor a b (Real.sqrt p)
  rw [Real.sq_sqrt hp] at hfactor
  linarith

private theorem sqrtMajorant_tangent (a b : ℝ) :
    sqrtMajorant a b (a ^ 2) = (2 * a * (a + b) ^ 2) * a := by
  have h := sqrtMajorant_factor a b a
  simpa using sub_eq_zero.mp (by simpa using h)

private theorem sqrtMajorant_endpoint (a b : ℝ) :
    sqrtMajorant a b (b ^ 2) = (2 * a * (a + b) ^ 2) * b := by
  have h := sqrtMajorant_factor a b b
  simpa using sub_eq_zero.mp (by simpa using h)

/-- The populations of an aligned tetrahedral ray reach the proposed square-root sum. -/
theorem tetrahedral_sqrt_sum_attainment :
    Real.sqrt (1 / 2) + 3 * Real.sqrt (1 / 6) = Real.sqrt (2 + Real.sqrt 3) := by
  let a : ℝ := Real.sqrt (1 / 6)
  let b : ℝ := Real.sqrt (1 / 2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha₂ : a ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
  have hb₂ : b ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hab : 6 * a * b = Real.sqrt 3 := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    calc
      (6 * a * b) ^ 2 = 36 * a ^ 2 * b ^ 2 := by ring
      _ = 3 := by rw [ha₂, hb₂]; norm_num
      _ = (Real.sqrt 3) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
  change b + 3 * a = _
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2 + Real.sqrt 3)]
  calc
    (b + 3 * a) ^ 2 = b ^ 2 + 6 * a * b + 9 * a ^ 2 := by ring
    _ = 2 + Real.sqrt 3 := by rw [ha₂, hb₂, hab]; ring

/-- Sharp square-root sum bound for four real tetrahedral populations.
Only the population range and the two moments enter the bound. -/
theorem tetrahedral_sqrt_sum_le (p₀ p₁ p₂ p₃ : ℝ)
    (h₀ : 0 ≤ p₀ ∧ p₀ ≤ 1 / 2) (h₁ : 0 ≤ p₁ ∧ p₁ ≤ 1 / 2)
    (h₂ : 0 ≤ p₂ ∧ p₂ ≤ 1 / 2) (h₃ : 0 ≤ p₃ ∧ p₃ ≤ 1 / 2)
    (hsum : p₀ + p₁ + p₂ + p₃ = 1)
    (hsquares : p₀ ^ 2 + p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = 1 / 3) :
    Real.sqrt p₀ + Real.sqrt p₁ + Real.sqrt p₂ + Real.sqrt p₃ ≤
      Real.sqrt (2 + Real.sqrt 3) := by
  let a : ℝ := Real.sqrt (1 / 6)
  let b : ℝ := Real.sqrt (1 / 2)
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha₂ : a ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
  have hb₂ : b ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have cs : 0 < 2 * a * (a + b) ^ 2 := by positivity
  have m₀ := sqrtMajorant_le a b p₀ ha.le h₀.1 (Real.sqrt_le_sqrt h₀.2)
  have m₁ := sqrtMajorant_le a b p₁ ha.le h₁.1 (Real.sqrt_le_sqrt h₁.2)
  have m₂ := sqrtMajorant_le a b p₂ ha.le h₂.1 (Real.sqrt_le_sqrt h₂.2)
  have m₃ := sqrtMajorant_le a b p₃ ha.le h₃.1 (Real.sqrt_le_sqrt h₃.2)
  rw [← tetrahedral_sqrt_sum_attainment]
  change Real.sqrt p₀ + Real.sqrt p₁ + Real.sqrt p₂ + Real.sqrt p₃ ≤ b + 3 * a
  apply (mul_le_mul_iff_right₀ cs).mp
  calc
    _ ≤ sqrtMajorant a b p₀ + sqrtMajorant a b p₁ +
        sqrtMajorant a b p₂ + sqrtMajorant a b p₃ := by
      linarith only [m₀, m₁, m₂, m₃]
    _ = sqrtMajorant a b (b ^ 2) + 3 * sqrtMajorant a b (a ^ 2) := by
      rw [ha₂, hb₂]
      unfold sqrtMajorant
      linear_combination (b ^ 2 + 2 * a * b + 3 * a ^ 2) * hsum - hsquares
    _ = (2 * a * (a + b) ^ 2) * (b + 3 * a) := by
      rw [sqrtMajorant_endpoint, sqrtMajorant_tangent]
      ring

/-- The squared overlap numerator, in the normalization of the phase witness. -/
theorem tetrahedral_sqrt_sum_sq_le (p₀ p₁ p₂ p₃ : ℝ)
    (h₀ : 0 ≤ p₀ ∧ p₀ ≤ 1 / 2) (h₁ : 0 ≤ p₁ ∧ p₁ ≤ 1 / 2)
    (h₂ : 0 ≤ p₂ ∧ p₂ ≤ 1 / 2) (h₃ : 0 ≤ p₃ ∧ p₃ ≤ 1 / 2)
    (hsum : p₀ + p₁ + p₂ + p₃ = 1)
    (hsquares : p₀ ^ 2 + p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = 1 / 3) :
    (Real.sqrt p₀ + Real.sqrt p₁ + Real.sqrt p₂ + Real.sqrt p₃) ^ 2 ≤
      2 + Real.sqrt 3 := by
  have root := tetrahedral_sqrt_sum_le p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ hsum hsquares
  have squared := pow_le_pow_left₀ (by positivity : 0 ≤
    Real.sqrt p₀ + Real.sqrt p₁ + Real.sqrt p₂ + Real.sqrt p₃) root 2
  rwa [Real.sq_sqrt (by positivity : 0 ≤ 2 + Real.sqrt 3)] at squared

private theorem tetrahedral_coordinate_range (x y z : ℝ)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 1 / 3) :
    0 ≤ (1 + x + y + z) / 4 ∧ (1 + x + y + z) / 4 ≤ 1 / 2 := by
  have hsq : (x + y + z) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  obtain ⟨hl, hu⟩ := abs_le_of_sq_le_sq' hsq (by norm_num)
  constructor <;> linarith

/-- The four signed tetrahedral directions evaluated on a unit Bloch vector.
The coordinates are scaled by (1/\sqrt 3), so their squared sum is (1/3). -/
theorem tetrahedral_population_moments (x y z : ℝ)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 1 / 3) :
    let p₀ := (1 + x + y + z) / 4
    let p₁ := (1 + x - y - z) / 4
    let p₂ := (1 - x + y - z) / 4
    let p₃ := (1 - x - y + z) / 4
    (0 ≤ p₀ ∧ p₀ ≤ 1 / 2) ∧ (0 ≤ p₁ ∧ p₁ ≤ 1 / 2) ∧
    (0 ≤ p₂ ∧ p₂ ≤ 1 / 2) ∧ (0 ≤ p₃ ∧ p₃ ≤ 1 / 2) ∧
    p₀ + p₁ + p₂ + p₃ = 1 ∧ p₀ ^ 2 + p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = 1 / 3 := by
  dsimp
  refine ⟨tetrahedral_coordinate_range x y z h, ?_, ?_, ?_, by ring, ?_⟩
  · convert tetrahedral_coordinate_range x (-y) (-z) (by simpa [neg_sq] using h) using 1
  · convert tetrahedral_coordinate_range (-x) y (-z) (by simpa [neg_sq] using h) using 1
  · convert tetrahedral_coordinate_range (-x) (-y) z (by simpa [neg_sq] using h) using 1
  · linear_combination h / 4

end FixedMarginal
