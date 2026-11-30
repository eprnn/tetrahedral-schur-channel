import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace FixedMarginal

open scoped BigOperators Matrix

variable {ι κ : Type*} [Fintype κ]

/-- A complex disk point is a real convex combination of opposite unit phases. -/
private theorem disk_segment (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ (u : ℂ) (a b : ℝ), ‖u‖ = 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      z = (a : ℂ) * u + (b : ℂ) * (-u) := by
  by_cases h : z = 0
  · refine ⟨1, 1 / 2, 1 / 2, by simp, by norm_num, by norm_num, by norm_num, ?_⟩
    simp [h]
  · let r := ‖z‖
    have hr : 0 < r := norm_pos_iff.mpr h
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    let u := z / (r : ℂ)
    have hu : ‖u‖ = 1 := by
      simp [u, Complex.norm_real, r, h]
    refine ⟨u, (1 + r) / 2, (1 - r) / 2, hu, by linarith, by linarith, by ring, ?_⟩
    rw [mul_neg, ← sub_eq_add_neg, ← sub_mul]
    have he : (((1 + r) / 2 : ℝ) : ℂ) - (((1 - r) / 2 : ℝ) : ℂ) = (r : ℂ) := by
      push_cast
      ring
    rw [he]
    dsimp [u]
    field_simp

/-- The squared output norm of a complex linear map is convex along real segments. -/
private theorem gram_convex (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (x y : ι → ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (∑ j, ‖L ((a : ℂ) • x + (b : ℂ) • y) j‖ ^ 2) ≤
      a * (∑ j, ‖L x j‖ ^ 2) + b * (∑ j, ‖L y j‖ ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ht := norm_add_le ((a : ℂ) * L x j) ((b : ℂ) * L y j)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb] at ht
  have hs : ‖(a : ℂ) * L x j + (b : ℂ) * L y j‖ ^ 2 ≤
      (a * ‖L x j‖ + b * ‖L y j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ht 2
  calc
    _ ≤ (a * ‖L x j‖ + b * ‖L y j‖) ^ 2 := hs
    _ ≤ _ := by
      have he : a * ‖L x j‖ ^ 2 + b * ‖L y j‖ ^ 2 -
          (a * ‖L x j‖ + b * ‖L y j‖) ^ 2 =
          a * b * (‖L x j‖ - ‖L y j‖) ^ 2 := by
        conv_lhs =>
          rw [← mul_one (a * ‖L x j‖ ^ 2), ← mul_one (b * ‖L y j‖ ^ 2)]
          rw [← hab]
        ring
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖L x j‖ - ‖L y j‖))]

/-- Each point in the closed unit polydisc has a phase vector with at least as
large a Gram quadratic. A positive-semidefinite matrix can be used through
any factorization giving this squared output norm. -/
theorem polydisc_le_phase [Fintype ι] (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ w : ι → ℂ, (∀ i, ‖w i‖ = 1) ∧
      (∑ j, ‖L z j‖ ^ 2) ≤ ∑ j, ‖L w j‖ ^ 2 := by
  classical
  let q : (ι → ℂ) → ℝ := fun v => ∑ j, ‖L v j‖ ^ 2
  have hround : ∀ s : Finset ι, ∃ w : ι → ℂ,
      (∀ i ∈ s, ‖w i‖ = 1) ∧ (∀ i ∉ s, w i = z i) ∧ q z ≤ q w := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨z, by simp, by simp, le_rfl⟩
    | @insert i s hi ih =>
      obtain ⟨w, hphase, hfixed, hq⟩ := ih
      obtain ⟨u, a, b, hu, ha, hb, hab, hpoint⟩ :=
        disk_segment (w i) (by rw [hfixed i hi]; exact hz i)
      let x := Function.update w i u
      let y := Function.update w i (-u)
      have hw : w = (a : ℂ) • x + (b : ℂ) • y := by
        funext k
        by_cases hik : k = i
        · subst k
          simpa [x, y] using hpoint
        · simp only [Pi.add_apply, Pi.smul_apply, x, y, Function.update_of_ne hik,
            smul_eq_mul]
          rw [← add_mul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]
      have hconv : q w ≤ a * q x + b * q y := by
        simpa only [← hw] using gram_convex L x y a b ha hb hab
      have hbest : q w ≤ q x ∨ q w ≤ q y := by
        by_contra! hbad
        have hx := mul_le_mul_of_nonneg_left hbad.1.le ha
        have hy := mul_le_mul_of_nonneg_left hbad.2.le hb
        have hsum : a * q w + b * q w = q w := by rw [← add_mul, hab, one_mul]
        rcases ha.eq_or_lt with hzero | hpos
        · have hy' := mul_lt_mul_of_pos_left hbad.2 (by linarith : 0 < b)
          linarith
        · have hx' := mul_lt_mul_of_pos_left hbad.1 hpos
          linarith
      have finish (v : ℂ) (hv : ‖v‖ = 1) (hbetter : q w ≤ q (Function.update w i v)) :
          ∃ w' : ι → ℂ, (∀ k ∈ insert i s, ‖w' k‖ = 1) ∧
            (∀ k ∉ insert i s, w' k = z k) ∧ q z ≤ q w' := by
        refine ⟨Function.update w i v, ?_, ?_, hq.trans hbetter⟩
        · intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hks
          · simpa using hv
          · have hne : k ≠ i := fun he => hi (he ▸ hks)
            simpa [Function.update_of_ne hne] using hphase k hks
        · intro k hk
          simp only [Finset.mem_insert, not_or] at hk
          simpa [Function.update_of_ne hk.1] using hfixed k hk.2
      rcases hbest with hx | hy
      · exact finish u hu hx
      · exact finish (-u) (by simpa using hu) hy
  obtain ⟨w, hw, _, hqw⟩ := hround Finset.univ
  exact ⟨w, fun i => hw i (Finset.mem_univ i), hqw⟩


/-- The diagonal of a square complex matrix with orthonormal rows lies in the
closed unit polydisc. The right-unitary equation is the only input needed. -/
theorem unitary_diagonal_norm_le_one [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U * U.conjTranspose = 1) (i : ι) : ‖U i i‖ ≤ 1 := by
  have hrow := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hU
  change ((U * U.conjTranspose) i i).re = ((1 : Matrix ι ι ℂ) i i).re at hrow
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    Complex.mul_conj', Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re, Matrix.one_apply_eq,
    Complex.one_re] at hrow
  have hii : ‖U i i‖ ^ 2 ≤ ∑ j, ‖U i j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (‖U i j‖)) (Finset.mem_univ i)
  rw [hrow] at hii
  nlinarith [norm_nonneg (U i i)]

/-- A phase-only upper bound on a Gram quadratic bounds the diagonal witness
of every complex unitary, including nondiagonal rivals. -/
theorem unitary_diagonal_gram_le [Fintype ι] [DecidableEq ι]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (c : ℝ)
    (hphase : ∀ w : ι → ℂ, (∀ i, ‖w i‖ = 1) → (∑ j, ‖L w j‖ ^ 2) ≤ c)
    (U : Matrix ι ι ℂ) (hU : U * U.conjTranspose = 1) :
    (∑ j, ‖L (fun i => U i i) j‖ ^ 2) ≤ c := by
  obtain ⟨w, hw, hle⟩ := polydisc_le_phase L _ (unitary_diagonal_norm_le_one U hU)
  exact hle.trans (hphase w hw)


/-- The Gram form equals the squared output norm, with no normalization
built into the input vector. -/
theorem gram_quadratic_eq [Fintype ι] (B : Matrix κ ι ℂ) (z : ι → ℂ) :
    (star z ⬝ᵥ (B.conjTranspose * B) *ᵥ z).re =
      ∑ j, ‖(B *ᵥ z) j‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.re_sum,
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- A real quadratic bound for all unit phases also bounds the same witness
on every unitary diagonal. This specialization uses a Hermitian projection. -/
theorem unitary_diagonal_projection_le [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P.conjTranspose = P) (hIdem : P * P = P)
    (c : ℝ)
    (hphase : ∀ w : ι → ℂ, (∀ i, ‖w i‖ = 1) → (star w ⬝ᵥ P *ᵥ w).re ≤ c)
    (U : Matrix ι ι ℂ) (hU : U * U.conjTranspose = 1) :
    let d := fun i => U i i
    (star d ⬝ᵥ P *ᵥ d).re ≤ c := by
  have heq (z : ι → ℂ) :
      (star z ⬝ᵥ P *ᵥ z).re = ∑ j, ‖(P *ᵥ z) j‖ ^ 2 := by
    simpa only [hP, hIdem] using gram_quadratic_eq P z
  dsimp only
  rw [heq]
  apply unitary_diagonal_gram_le P.mulVecLin c _ U hU
  intro w hw
  simpa only [Matrix.mulVecLin_apply, ← heq] using hphase w hw

end FixedMarginal
