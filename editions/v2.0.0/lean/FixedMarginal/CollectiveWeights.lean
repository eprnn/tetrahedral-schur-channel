import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar geometry of the four channels in the two-use construction.
The results here concern sector weights. They do not assert that an
orbit realizes the assumed sectors or that a channel witness is optimal. -/

namespace FixedMarginal.CollectiveWeights

structure Sectors where
  pp : ℝ
  pq : ℝ
  qp : ℝ
  qq : ℝ

def Sectors.total (x : Sectors) : ℝ := x.pp + x.pq + x.qp + x.qq

def Sectors.nonneg (x : Sectors) : Prop :=
  0 ≤ x.pp ∧ 0 ≤ x.pq ∧ 0 ≤ x.qp ∧ 0 ≤ x.qq

def productWeights (a : ℝ) : Sectors :=
  ⟨a ^ 2, a * (1 - a), a * (1 - a), (1 - a) ^ 2⟩

def bellWeights (q : ℝ) : Sectors := ⟨q, 0, 0, 1 - q⟩

def mix (t : ℝ) (x y : Sectors) : Sectors :=
  ⟨t * x.pp + (1 - t) * y.pp, t * x.pq + (1 - t) * y.pq,
   t * x.qp + (1 - t) * y.qp, t * x.qq + (1 - t) * y.qq⟩

def residual (x y : Sectors) : Sectors :=
  ⟨x.pp - y.pp, x.pq - y.pq, x.qp - y.qp, x.qq - y.qq⟩

def Sectors.l1 (x : Sectors) : ℝ :=
  |x.pp| + |x.pq| + |x.qp| + |x.qq|

/-- Here b is the target's one-use Q mass and a = 1 - b. The definition
is also valid at q = 1, where b = 0 and the Bell row suffices. -/
noncomputable def mixtureWeight (q b : ℝ) : ℝ := (1 - b) * b / (q * (1 - q))

noncomputable def competitor (q b : ℝ) : Sectors :=
  mix (mixtureWeight q b) (productWeights q) (bellWeights q)

theorem product_feasible (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (productWeights a).nonneg ∧ (productWeights a).total = 1 := by
  constructor
  · have h := mul_nonneg ha (sub_nonneg.mpr ha1)
    exact ⟨sq_nonneg a, h, h, sq_nonneg (1 - a)⟩
  · unfold Sectors.total productWeights
    ring

theorem bell_feasible (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (bellWeights q).nonneg ∧ (bellWeights q).total = 1 := by
  constructor
  · exact ⟨hq, le_rfl, le_rfl, sub_nonneg.mpr hq1⟩
  · unfold Sectors.total bellWeights
    ring

theorem mix_feasible (t : ℝ) (x y : Sectors) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : x.nonneg) (hy : y.nonneg) (hxt : x.total = 1) (hyt : y.total = 1) :
    (mix t x y).nonneg ∧ (mix t x y).total = 1 := by
  have hc := sub_nonneg.mpr ht1
  obtain ⟨hxp, hxq, hxr, hxs⟩ := hx
  obtain ⟨hyp, hyq, hyr, hys⟩ := hy
  refine ⟨⟨add_nonneg (mul_nonneg ht hxp) (mul_nonneg hc hyp),
    add_nonneg (mul_nonneg ht hxq) (mul_nonneg hc hyq),
    add_nonneg (mul_nonneg ht hxr) (mul_nonneg hc hyr),
    add_nonneg (mul_nonneg ht hxs) (mul_nonneg hc hys)⟩, ?_⟩
  have h : (mix t x y).total = t * x.total + (1 - t) * y.total := by
    unfold Sectors.total mix
    ring
  rw [h, hxt, hyt]
  ring

theorem blend_feasible_and_matches (q b : ℝ) (hq : 1 / 2 ≤ q)
    (hb : 0 ≤ b) (hbq : b ≤ 1 - q) :
    (0 ≤ mixtureWeight q b ∧ mixtureWeight q b ≤ 1) ∧
      mixtureWeight q b * (q * (1 - q)) = (1 - b) * b := by
  have hql : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hmono : (1 - b) * b ≤ q * (1 - q) := by
    have hs : 0 ≤ (1 - q - b) * (q - b) :=
      mul_nonneg (sub_nonneg.mpr hbq) (by linarith)
    nlinarith
  by_cases hqend : q = 1
  · have hbend : b = 0 := by linarith
    simp [hqend, hbend, mixtureWeight]
  · have hden : 0 < q * (1 - q) :=
      mul_pos hql (sub_pos.mpr (lt_of_le_of_ne hq1 hqend))
    refine ⟨⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hb1) hb) hden.le,
      (div_le_one hden).mpr hmono⟩, ?_⟩
    unfold mixtureWeight
    exact div_mul_cancel₀ _ hden.ne'

/-- The end sectors are shifted exactly enough to keep the middle sectors
equal to the target, while the competitor is a convex mixture. -/
theorem competitor_geometry (q b : ℝ) (hq : 1 / 2 ≤ q)
    (hb : 0 ≤ b) (hbq : b ≤ 1 - q) :
    (competitor q b).nonneg ∧ (competitor q b).total = 1 ∧
    competitor q b =
      ⟨q - (1 - b) * b, (1 - b) * b, (1 - b) * b, 1 - q - (1 - b) * b⟩ := by
  obtain ⟨⟨ht, ht1⟩, hmatch⟩ := blend_feasible_and_matches q b hq hb hbq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  obtain ⟨hp, hpt⟩ := product_feasible q hq0 hq1
  obtain ⟨ho, hot⟩ := bell_feasible q hq0 hq1
  obtain ⟨hn, ht'⟩ := mix_feasible _ _ _ ht ht1 hp ho hpt hot
  refine ⟨hn, ht', ?_⟩
  have hpp : mixtureWeight q b * q ^ 2 + (1 - mixtureWeight q b) * q =
      q - (1 - b) * b := by nlinarith only [hmatch]
  have hqq : mixtureWeight q b * (1 - q) ^ 2 +
      (1 - mixtureWeight q b) * (1 - q) = 1 - q - (1 - b) * b := by
    nlinarith only [hmatch]
  simp [competitor, mix, productWeights, bellWeights, hpp, hqq, hmatch]

/-- Orthogonal sector residuals transfer a single mass between PP and QQ. -/
theorem residual_geometry (q b : ℝ) (hq : 1 / 2 ≤ q)
    (hb : 0 ≤ b) (hbq : b ≤ 1 - q) :
    residual (productWeights (1 - b)) (competitor q b) =
      ⟨1 - b - q, 0, 0, -(1 - b - q)⟩ := by
  rw [(competitor_geometry q b hq hb hbq).2.2]
  unfold residual productWeights
  congr 1 <;> ring

/-- The l1 residual of the *normalized* four sector weights gives the
candidate unhalved distance, with λ = 2b. -/
theorem normalized_residual (q b : ℝ) (hq : 1 / 2 ≤ q)
    (hb : 0 ≤ b) (hbq : b ≤ 1 - q) :
    (residual (productWeights (1 - b)) (competitor q b)).l1 =
      max 0 (2 * (1 - q) - 2 * b) := by
  rw [residual_geometry q b hq hb hbq]
  have h : 0 ≤ 1 - b - q := by linarith
  have hm : 0 ≤ 2 * (1 - q) - 2 * b := by linarith
  change |1 - b - q| + |(0 : ℝ)| + |(0 : ℝ)| + |-(1 - b - q)| =
    max 0 (2 * (1 - q) - 2 * b)
  rw [abs_neg, abs_of_nonneg h, max_eq_right hm]
  ring

/-- The tetrahedral specialization in the manuscript's dephasing variable. -/
theorem tetrahedral_normalized_residual (noise : ℝ) (hnoise : 0 ≤ noise)
    (hbelow : noise ≤ 1 - Real.sqrt 3 / 2) :
    (residual (productWeights (1 - noise / 2))
      (competitor ((2 + Real.sqrt 3) / 4) (noise / 2))).l1 =
      max 0 (1 - Real.sqrt 3 / 2 - noise) := by
  have hq : 1 / 2 ≤ (2 + Real.sqrt 3) / 4 := by linarith [Real.sqrt_nonneg 3]
  have hb : 0 ≤ noise / 2 := by linarith
  have hbq : noise / 2 ≤ 1 - (2 + Real.sqrt 3) / 4 := by linarith
  rw [normalized_residual _ _ hq hb hbq]
  congr 1
  ring

end FixedMarginal.CollectiveWeights
