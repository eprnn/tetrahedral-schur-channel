import FixedMarginal.Tetrahedron
import FixedMarginal.Threshold
import Mathlib.Tactic.LinearCombination

/-! A finite certificate for the local monomial tetrahedral twirl. -/

namespace FixedMarginal

open Matrix
open scoped BigOperators Matrix ComplexOrder

private abbrev GI := Int × Int
private abbrev Four := Fin 4

/-- The even permutations in lexicographic order. -/
def tetraTwirlPerm : Fin 12 → Four → Four :=
  ![![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2],
    ![1, 0, 3, 2], ![1, 2, 0, 3], ![1, 3, 2, 0],
    ![2, 0, 1, 3], ![2, 1, 3, 0], ![2, 3, 0, 1],
    ![3, 0, 2, 1], ![3, 1, 0, 2], ![3, 2, 1, 0]]

private def gzero : GI := (0, 0)
private def gone : GI := (1, 0)
private def gi : GI := (0, 1)
private def gmi : GI := (0, -1)
private def gadd (x y : GI) : GI := (x.1 + y.1, x.2 + y.2)
private def gmul (x y : GI) : GI := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def gconj (x : GI) : GI := (x.1, -x.2)
private def gtimes (k : Int) (x : GI) : GI := (k*x.1, k*x.2)
private def gdelta (i j : Four) : GI := if i = j then gone else gzero

private def gsum : {n : ℕ} → (Fin n → GI) → GI
  | 0, _ => gzero
  | _ + 1, f => gadd (f 0) (gsum (fun j => f j.succ))

private def ga : Four → Four → GI :=
  ![![gzero, gone, gone, gone],
    ![gone, gzero, gi, gmi],
    ![gone, gmi, gzero, gi],
    ![gone, gi, gmi, gzero]]

private def gd (r : Fin 12) (i : Four) : GI :=
  if i = 0 then gone else gconj (ga (tetraTwirlPerm r i) (tetraTwirlPerm r 0))

private def gm (r : Fin 12) (i k : Four) : GI :=
  gmul (gd r i) (gdelta (tetraTwirlPerm r i) k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem gkernel (i j k l : Four) :
    gsum (fun r => gmul (gm r i k) (gconj (gm r j l))) =
      gadd (gtimes 3 (gmul (gdelta i j) (gdelta k l))) (gmul (ga i j) (ga l k)) := by
  have certificate : ∀ i j k l : Four,
      gsum (fun r => gmul (gm r i k) (gconj (gm r j l))) =
        gadd (gtimes 3 (gmul (gdelta i j) (gdelta k l))) (gmul (ga i j) (ga l k)) := by
    decide
  exact certificate i j k l

set_option maxRecDepth 10000 in
private theorem gd_unit : ∀ (r : Fin 12) (i : Four), gmul (gd r i) (gconj (gd r i)) = gone := by
  decide

set_option maxRecDepth 10000 in
theorem tetraTwirlPerm_injective : ∀ r, Function.Injective (tetraTwirlPerm r) := by
  decide

private def toC (x : GI) : ℂ := ⟨x.1, x.2⟩

@[simp] private theorem toC_add (x y : GI) : toC (gadd x y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC, gadd]

@[simp] private theorem toC_mul (x y : GI) : toC (gmul x y) = toC x * toC y := by
  apply Complex.ext <;> simp [toC, gmul, Complex.mul_re, Complex.mul_im]

@[simp] private theorem toC_conj (x : GI) : toC (gconj x) = star (toC x) := by
  apply Complex.ext <;> simp [toC, gconj]

@[simp] private theorem toC_times (k : Int) (x : GI) : toC (gtimes k x) = (k : ℂ) * toC x := by
  apply Complex.ext <;> simp [toC, gtimes, Complex.mul_re, Complex.mul_im]

@[simp] private theorem toC_sum {n : ℕ} (f : Fin n → GI) : toC (gsum f) = ∑ i, toC (f i) := by
  induction n with
  | zero => apply Complex.ext <;> simp [gsum, toC, gzero]
  | succ n ih => rw [Fin.sum_univ_succ]; simp [gsum, ih]

@[simp] private theorem toC_delta (i j : Four) :
    toC (gdelta i j) = (1 : Matrix Four Four ℂ) i j := by
  by_cases h : i = j <;> simp [gdelta, gone, gzero, h, toC, Matrix.one_apply]
  all_goals apply Complex.ext <;> simp

@[simp] private theorem toC_a (i j : Four) : toC (ga i j) = tetraNumerator i j := by
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [ga, tetraNumerator, toC, gzero, gone, gi, gmi]

/-- Fix the common phase by setting the phase of row zero to one. -/
def tetraTwirlPhase (r : Fin 12) (i : Four) : ℂ := toC (gd r i)

theorem tetraTwirlPhase_unit (r : Fin 12) (i : Four) : ‖tetraTwirlPhase r i‖ = 1 := by
  have h := congrArg toC (gd_unit r i)
  simp only [toC_mul, toC_conj] at h
  change tetraTwirlPhase r i * star (tetraTwirlPhase r i) = toC gone at h
  rw [Complex.star_def, Complex.mul_conj] at h
  have h1 : toC gone = 1 := by apply Complex.ext <;> norm_num [toC, gone]
  rw [h1] at h
  have hn : Complex.normSq (tetraTwirlPhase r i) = 1 := by exact_mod_cast h
  rw [Complex.normSq_eq_norm_sq] at hn
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).1 (hn.trans (one_pow 2).symm)

/-- The r-th action is conjugation by a monomial unitary. -/
def tetraTwirlMonomial (r : Fin 12) : Matrix Four Four ℂ :=
  fun i k => tetraTwirlPhase r i * (1 : Matrix Four Four ℂ) (tetraTwirlPerm r i) k

theorem tetraTwirlMonomial_unitary (r : Fin 12) :
    tetraTwirlMonomial r * (tetraTwirlMonomial r)ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tetraTwirlMonomial, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp [apply_ite, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      tetraTwirlPhase_unit]
  · have hne : tetraTwirlPerm r i ≠ tetraTwirlPerm r j := fun he =>
      h (tetraTwirlPerm_injective r he)
    rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hi : tetraTwirlPerm r i = k
    · have hj : tetraTwirlPerm r j ≠ k := fun he => hne (hi.trans he.symm)
      simp [hi, hj]
    · simp [hi]

private theorem kernel (i j k l : Four) :
    (∑ r, tetraTwirlMonomial r i k * star (tetraTwirlMonomial r j l)) =
      3 * ((1 : Matrix Four Four ℂ) i j * (1 : Matrix Four Four ℂ) k l) +
        tetraNumerator i j * tetraNumerator l k := by
  have h := congrArg toC (gkernel i j k l)
  simpa [gm, tetraTwirlPhase, tetraTwirlMonomial] using h

noncomputable def tetraTwirl (X : Matrix Four Four ℂ) : Matrix Four Four ℂ :=
  (1 / 12 : ℂ) • ∑ r, tetraTwirlMonomial r * X * (tetraTwirlMonomial r)ᴴ

private theorem monomial_entry (r : Fin 12) (X : Matrix Four Four ℂ) (i j : Four) :
    (tetraTwirlMonomial r * X * (tetraTwirlMonomial r)ᴴ) i j =
      ∑ k, ∑ l, (tetraTwirlMonomial r i k * star (tetraTwirlMonomial r j l)) * X k l := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem tetraTwirl_apply (X : Matrix Four Four ℂ) (i j : Four) :
    tetraTwirl X i j = (1 / 12 : ℂ) * ∑ r,
      tetraTwirlPhase r i * star (tetraTwirlPhase r j) *
        X (tetraTwirlPerm r i) (tetraTwirlPerm r j) := by
  simp only [tetraTwirl, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, monomial_entry]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single (tetraTwirlPerm r i)]
  · rw [Finset.sum_eq_single (tetraTwirlPerm r j)]
    · simp [tetraTwirlMonomial]
    · intro l _ hl
      simp [tetraTwirlMonomial, Ne.symm hl]
    · simp
  · intro k _ hk
    simp [tetraTwirlMonomial, Matrix.one_apply, Ne.symm hk]
  · simp

private theorem tetraScale_sq' : tetraScale ^ 2 = (1 / 3 : ℂ) := by
  have h : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  simp only [tetraScale, Complex.ofReal_div, Complex.ofReal_one, div_pow, one_pow, h]

/-- Coefficients of the same twirl, convenient for tensor extensions. -/
theorem tetraTwirl_kernel (i j k l : Four) :
    (1 / 12 : ℂ) * (∑ r, tetraTwirlMonomial r i k * star (tetraTwirlMonomial r j l)) =
      (tetraP i j * tetraP l k + (1 - tetraP) i j * (1 - tetraP) l k) / 2 := by
  rw [kernel, tetraP, tetraGram, tetraH]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  have hsym : (1 : Matrix Four Four ℂ) l k = (1 : Matrix Four Four ℂ) k l := by
    simp [Matrix.one_apply, eq_comm]
  rw [hsym]
  linear_combination -(tetraNumerator i j * tetraNumerator l k / 4) * tetraScale_sq'

private theorem numerator_twirl (X : Matrix Four Four ℂ) :
    tetraTwirl X = (X.trace / 4) • (1 : Matrix Four Four ℂ) +
      ((tetraNumerator * X).trace / 12) • tetraNumerator := by
  ext i j
  simp only [tetraTwirl, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, monomial_entry,
    Matrix.add_apply]
  calc
    _ = (1 / 12 : ℂ) * ∑ k, ∑ l,
          (∑ r, tetraTwirlMonomial r i k * star (tetraTwirlMonomial r j l)) * X k l := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp only [kernel, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [show (∑ k, ∑ l, (1 : Matrix Four Four ℂ) k l * X k l) = X.trace from by
        simp [Matrix.one_apply, Matrix.trace]]
      rw [show (∑ k, ∑ l, tetraNumerator l k * X k l) =
          (tetraNumerator * X).trace from by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rw [Finset.sum_comm]]
      ring

/-- For arbitrary complex symbols the monomial twirl is the orthogonal
projection onto the P and Q scalar sectors. -/
theorem tetraTwirl_eq_projection (X : Matrix Four Four ℂ) :
    tetraTwirl X = ((tetraP * X).trace / 2) • tetraP +
      (((1 - tetraP) * X).trace / 2) • (1 - tetraP) := by
  rw [numerator_twirl, tetraP, tetraGram, tetraH]
  ext i j
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul, one_mul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  linear_combination -((tetraNumerator * X).trace * tetraNumerator i j / 4) * tetraScale_sq'

private theorem complement_posSemidef : (1 - tetraP).PosSemidef := by
  have hh : (1 - tetraP)ᴴ = 1 - tetraP := by simp [tetraP_herm]
  have hs : (1 - tetraP) * (1 - tetraP) = 1 - tetraP := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, tetraP_sq, sub_self, sub_zero]
  have h := Matrix.posSemidef_self_mul_conjTranspose (1 - tetraP)
  change ((1 - tetraP) * (1 - tetraP)ᴴ).PosSemidef at h
  rw [hh, hs] at h
  exact h

private theorem trace_outer_nonneg (S : Matrix Four Four ℂ) (hS : S.PosSemidef)
    (z : Four → ℂ) : 0 ≤ (S * vecMulVec z (star z)).trace := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  exact hS.2 z

/-- The phase outer product has positive normalized sector masses that sum
to one. The sector symbols themselves are twice the projections. -/
theorem tetraTwirl_phase_sectorWeights (z : Four → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    let X := vecMulVec z (star z)
    let p := (tetraP * X).trace.re / 4
    let w := ((1 - tetraP) * X).trace.re / 4
    0 ≤ p ∧ 0 ≤ w ∧ p + w = 1 ∧
      tetraTwirl X = (2 * p) • tetraP + (2 * w) • (1 - tetraP) := by
  dsimp only
  let X := vecMulVec z (star z)
  let Q := 1 - tetraP
  have hp : 0 ≤ (tetraP * X).trace :=
    trace_outer_nonneg tetraP tetraP_posSemidef z
  have hq : 0 ≤ (Q * X).trace :=
    trace_outer_nonneg Q complement_posSemidef z
  have hp' := Complex.nonneg_iff.mp hp
  have hq' := Complex.nonneg_iff.mp hq
  have htrace : X.trace = 4 := by
    rw [Matrix.trace_vecMulVec]
    simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  have hsum : (tetraP * X).trace + (Q * X).trace = 4 := by
    rw [← Matrix.trace_add, ← Matrix.add_mul]
    have h : tetraP + Q = 1 := by simp [Q]
    rwa [h, one_mul]
  have hreal := congrArg Complex.re hsum
  have hr4 : (4 : ℂ).re = 4 := by norm_num
  rw [Complex.add_re, hr4] at hreal
  refine ⟨div_nonneg hp'.1 (by norm_num), div_nonneg hq'.1 (by norm_num), ?_, ?_⟩
  · change (tetraP * X).trace.re / 4 + (Q * X).trace.re / 4 = 1
    linarith
  · change tetraTwirl X = _
    rw [tetraTwirl_eq_projection]
    have h (x : ℂ) (hi : 0 = x.im) : x / 2 = ((2 * (x.re / 4) : ℝ) : ℂ) := by
      have hx : x = ((x.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [← hi]
      rw [hx]
      simp only [Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    rw [h _ hp'.2, h _ hq'.2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rfl

end FixedMarginal
