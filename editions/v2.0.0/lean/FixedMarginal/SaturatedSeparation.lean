import FixedMarginal.SaturatedEquality
import FixedMarginal.SaturatedMoment

namespace FixedMarginal.SaturatedSeparation

open SaturatedEquality
open scoped BigOperators

/-- The pair marginal at the two sites other than `i`. -/
def pair (x : Sector → ℝ) (i : Fin 3) : ℝ :=
  ∑ s, if ∀ j : Fin 3, j ≠ i → s j = 0 then x s else 0

def pairSum (x : Sector → ℝ) : ℝ := ∑ i, pair x i

/-- Strict separation at the level of measured sector laws throughout the
positive-defect interval. The rival law must obey the one-site cap and the
moment separator when all its one-site marginals attain the cap. -/
theorem sector_l1_strict (target rival : Sector → ℝ) (a : ℝ)
    (ha : (2 + Real.sqrt 3) / 4 < a) (ha1 : a ≤ 1)
    (htotal : ∑ s, target s = ∑ s, rival s)
    (hfirst : ∀ i, contrast target i = a)
    (hpair : ∀ i, pair target i = a ^ 2)
    (htriple : target ppp = a ^ 3)
    (hcap : ∀ i, contrast rival i ≤ (2 + Real.sqrt 3) / 4)
    (hseparator : (∀ i, contrast rival i = (2 + Real.sqrt 3) / 4) →
      0 ≤ saturatedMoment (Real.sqrt 3) (pairSum rival) (rival ppp)) :
    2 * (a - (2 + Real.sqrt 3) / 4) < ∑ s, |target s - rival s| := by
  let q : ℝ := (2 + Real.sqrt 3) / 4
  let δ : ℝ := a - q
  let x : Sector → ℝ := fun s => target s - rival s
  have hr : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrlo : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have hrhi : Real.sqrt 3 ≤ 2 := by
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have hδ : 0 < δ := sub_pos.mpr ha
  have hδmax : δ ≤ 1 / 8 := by
    dsimp [δ, q]
    linarith
  change 2 * δ < ∑ s, |x s|
  by_contra! hnorm
  have hxbal : ∑ s, x s = 0 := by
    simp [x, Finset.sum_sub_distrib, htotal]
  have hxfirst (i : Fin 3) : contrast x i = a - contrast rival i := by
    unfold contrast
    have hterm (s : Sector) :
        (if s i = 0 then x s else 0) =
          (if s i = 0 then target s else 0) - (if s i = 0 then rival s else 0) := by
      split <;> simp_all [x]
    simp_rw [hterm, Finset.sum_sub_distrib]
    change contrast target i - contrast rival i = a - contrast rival i
    rw [hfirst]
  have hxcap (i : Fin 3) : δ ≤ contrast x i := by
    rw [hxfirst]
    exact sub_le_sub_left (hcap i) a
  obtain ⟨hsat, hshift⟩ := three_contrasts_saturate x δ hxbal hxcap hnorm
  have hvsat (i : Fin 3) : contrast rival i = q := by
    have h := hsat i
    rw [hxfirst] at h
    dsimp [δ] at h
    linarith
  have hvt : rival ppp = a ^ 3 - δ := by
    have h := hshift ppp
    simp [x, htriple] at h
    linarith
  have hvpair (i : Fin 3) : pair rival i = a ^ 2 - δ := by
    have hxpair : pair x i = pair target i - pair rival i := by
      unfold pair
      have hterm (s : Sector) :
          (if ∀ j : Fin 3, j ≠ i → s j = 0 then x s else 0) =
            (if ∀ j : Fin 3, j ≠ i → s j = 0 then target s else 0) -
              (if ∀ j : Fin 3, j ≠ i → s j = 0 then rival s else 0) := by
        split <;> simp_all [x]
      simp_rw [hterm, Finset.sum_sub_distrib]
    have hxs : pair x i = δ := by
      unfold pair
      rw [Finset.sum_eq_single ppp]
      · simp [ppp, hshift]
      · intro s _ hs
        by_cases ht : s = qqq
        · subst s
          have hj : ∃ j : Fin 3, j ≠ i := by
            by_cases hi : i = 0
            · exact ⟨1, by simp [hi]⟩
            · exact ⟨0, Ne.symm hi⟩
          obtain ⟨j, hj⟩ := hj
          have hn : ¬ ∀ j : Fin 3, j ≠ i → qqq j = 0 := fun hall => by
            have h := hall j hj
            change (1 : Fin 2) = 0 at h
            omega
          simp [hn]
        · simp [hshift s, hs, ht]
      · simp
    rw [hxpair, hpair] at hxs
    linarith
  have hvs : pairSum rival = 3 * (a ^ 2 - δ) := by
    simp [pairSum, hvpair, nsmul_eq_mul]
    ring
  have haa : q + δ = a := by
    dsimp [δ]
    ring
  have hbad := saturatedMoment_candidate_neg (Real.sqrt 3) δ hr hδ hδmax hrhi
  change saturatedMoment (Real.sqrt 3) (3 * ((q + δ) ^ 2 - δ)) ((q + δ) ^ 3 - δ) < 0 at hbad
  rw [haa, ← hvs, ← hvt] at hbad
  exact (not_lt_of_ge (hseparator hvsat)) hbad

/-- The separator is affine in the last two moment coordinates at fixed `r`. -/
theorem moment_of_convex_average {R : Type*} [Fintype R]
    (w pairs triples : R → ℝ) (r : ℝ) (hw : ∑ k, w k = 1) :
    saturatedMoment r (∑ k, w k * pairs k) (∑ k, w k * triples k) =
      ∑ k, w k * saturatedMoment r (pairs k) (triples k) := by
  let q : ℝ := (2 + r) / 4
  let c : ℝ := 5 * r / 36
  let b : ℝ := 2 * q ^ 3 - c * (3 * q ^ 2)
  have hform (p t : ℝ) : saturatedMoment r p t = t + (c - q) * p + b := by
    unfold saturatedMoment saturatedCumulant
    change t - q * p + 2 * q ^ 3 + c * (p - 3 * q ^ 2) = _
    dsimp [b]
    ring
  simp_rw [hform, mul_add, Finset.sum_add_distrib]
  have hpair (k : R) : w k * ((c - q) * pairs k) = (c - q) * (w k * pairs k) := by
    ring
  simp_rw [hpair, ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul]

/-- A saturated finite convex law inherits the separator from its rows.
The inputs list first moments, pair sums and triple moments of the rows. -/
theorem separator_of_convex_average {R : Type*} [Fintype R]
    (w pairs triples : R → ℝ) (first : R → Fin 3 → ℝ) (r : ℝ)
    (hw : ∀ k, 0 ≤ w k) (hnorm : ∑ k, w k = 1)
    (hcap : ∀ k i, first k i ≤ (2 + r) / 4)
    (hsat : ∀ i, ∑ k, w k * first k i = (2 + r) / 4)
    (hsep : ∀ k, (∀ i, first k i = (2 + r) / 4) →
      0 ≤ saturatedMoment r (pairs k) (triples k)) :
    0 ≤ saturatedMoment r (∑ k, w k * pairs k) (∑ k, w k * triples k) := by
  rw [moment_of_convex_average w pairs triples r hnorm]
  apply Finset.sum_nonneg
  intro k _
  by_cases hzero : w k = 0
  · simp [hzero]
  have hk : 0 < w k := lt_of_le_of_ne (hw k) (Ne.symm hzero)
  apply mul_nonneg (hw k) (hsep k ?_)
  intro i
  exact row_eq_of_average_eq w (fun k => first k i) ((2 + r) / 4)
    hw hnorm (fun k => hcap k i) (hsat i) k hk

end FixedMarginal.SaturatedSeparation
