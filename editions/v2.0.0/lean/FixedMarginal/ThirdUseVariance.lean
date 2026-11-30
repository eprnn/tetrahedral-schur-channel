import FixedMarginal.FrameMoments
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

namespace FixedMarginal

open Matrix
open scoped BigOperators Matrix

/-- The bipartite reduced state corresponding to a coefficient matrix of a
pure vector across a bipartition. -/
noncomputable def coefficientMarginal {α : Type*} [Fintype α]
    (V : Matrix α (Fin 2) ℂ) : Matrix α α ℂ := V * Vᴴ

private theorem rowGram_herm {α β : Type*} [Fintype β] (V : Matrix α β ℂ) :
    (V * Vᴴ)ᴴ = V * Vᴴ := by simp [Matrix.conjTranspose_mul]

private theorem trace_sq_ge_diagonal_sq {α : Type*} [Fintype α]
    (R : Matrix α α ℂ) (hR : Rᴴ = R) :
    (∑ i, (R i i).re ^ 2) ≤ (R * R).trace.re := by
  have hentry (i j : α) : R j i = star (R i j) := by
    have h := congrArg (fun M : Matrix α α ℂ => M j i) hR
    simpa only [Matrix.conjTranspose_apply] using h.symm
  have htrace : (R * R).trace.re = ∑ i, ∑ j, Complex.normSq (R i j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hentry i j, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [htrace]
  apply Finset.sum_le_sum
  intro i _
  have h1 : (R i i).re ^ 2 ≤ Complex.normSq (R i i) := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (R i i).im]
  exact h1.trans (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (R i j))
    (Finset.mem_univ i))

/-- Every two-level Hermitian matrix of trace one has squared trace at least
one half. This requires neither positivity nor nonsingularity. -/
theorem qubit_purity_lower (R : Matrix (Fin 2) (Fin 2) ℂ) (hR : Rᴴ = R)
    (htr : R.trace = 1) : 1 / 2 ≤ (R * R).trace.re := by
  have h := trace_sq_ge_diagonal_sq R hR
  have hsum : (R 0 0).re + (R 1 1).re = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using congrArg Complex.re htr
  rw [Fin.sum_univ_two] at h
  nlinarith [sq_nonneg ((R 0 0).re - (R 1 1).re)]

/-- The nonzero spectrum of a pure-state marginal across a qubit cut has
purity at least one half. The proof compares the two Gram trace squares
directly, so rank and eigenvalue side conditions are unnecessary. -/
theorem coefficientMarginal_purity_lower {α : Type*} [Fintype α]
    (V : Matrix α (Fin 2) ℂ) (hV : (coefficientMarginal V).trace = 1) :
    1 / 2 ≤ (coefficientMarginal V * coefficientMarginal V).trace.re := by
  have htr : (Vᴴ * V).trace = 1 := by
    simpa only [coefficientMarginal, Matrix.trace_mul_comm V Vᴴ] using hV
  have hherm : (Vᴴ * V)ᴴ = Vᴴ * V := by
    simp [Matrix.conjTranspose_mul]
  have hcycle :
      ((V * Vᴴ) * (V * Vᴴ)).trace = ((Vᴴ * V) * (Vᴴ * V)).trace := by
    rw [Matrix.mul_assoc V Vᴴ, Matrix.trace_mul_comm V]
    simp only [Matrix.mul_assoc]
  simpa only [coefficientMarginal, hcycle] using qubit_purity_lower (Vᴴ * V) hherm htr

/-- A product-SIC second-moment identity and the three purity bounds give
the centered variance needed by the third-use Jensen bound. -/
theorem thirdUseVariance_of_collision
    (p : Fin 4 × Fin 4 → ℝ) (hNorm : ∑ i, p i = 1)
    (purA purB purAB : ℝ)
    (hA : 1 / 2 ≤ purA) (hB : 1 / 2 ≤ purB) (hAB : 1 / 2 ≤ purAB)
    (hCollision : ∑ i, p i ^ 2 = (1 + purA + purB + purAB) / 36) :
    1 / 144 ≤ ∑ i, (p i - 1 / 16) ^ 2 := by
  have hCenter : ∑ i, (p i - 1 / 16) ^ 2 = (∑ i, p i ^ 2) - 1 / 16 := by
    simp_rw [show ∀ x : ℝ, (x - 1 / 16) ^ 2 = x ^ 2 - (1 / 8) * x + 1 / 256
      from fun x => by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hNorm]
    norm_num
    ring
  rw [hCenter, hCollision]
  linarith

private noncomputable def sicRoot : ℝ := Real.sqrt 3
private noncomputable def sicLeft : ℝ := Real.sqrt (1 / 6)
private noncomputable def sicRight : ℝ := Real.sqrt (1 / 3)
private noncomputable def sicPhase (t : ℝ) : ℂ := ⟨-1 / 2, t / 2⟩

private theorem tetraW_entries : tetraW =
    !![((sicRoot * sicLeft : ℝ) : ℂ), 0;
       (sicLeft : ℂ), (sicRight : ℂ);
       (sicLeft : ℂ), (sicRight : ℂ) * sicPhase (-sicRoot);
       (sicLeft : ℂ), (sicRight : ℂ) * sicPhase sicRoot] := rfl

set_option maxHeartbeats 1000000 in
/-- Fourth moments of the concrete published tetrahedral analysis matrix.
Equivalently, the row effects sum in tensor square to one sixth of identity
plus swap. -/
theorem tetraW_fourth_moment (a b c d : Fin 2) :
    (∑ i, (tetraW i a * star (tetraW i b)) * (tetraW i c * star (tetraW i d))) =
      ((if a = b ∧ c = d then 1 else 0) + (if a = d ∧ c = b then 1 else 0)) / 6 := by
  have hroot : sicRoot ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hleft : sicLeft ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
  have hright : sicRight ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  rw [tetraW_entries]
  generalize sicRoot = t at hroot ⊢
  generalize sicLeft = x at hleft ⊢
  generalize sicRight = y at hright ⊢
  have ht4 : t ^ 4 = 9 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, hroot]; norm_num
  have hx4 : x ^ 4 = 1 / 36 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hleft]; norm_num
  have hy4 : y ^ 4 = 1 / 9 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hright]; norm_num
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    apply Complex.ext <;>
    norm_num [sicPhase, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Complex.mul_re, Complex.mul_im, Complex.star_def] <;>
    ring_nf <;> norm_num [hroot, hleft, hright, ht4, hx4, hy4] <;> ring

abbrev TwoQubitBasis := Fin 2 × Fin 2
abbrev ProductSicIndex := Fin 4 × Fin 4

/-- The product of the two actual tetrahedral analysis frames. -/
noncomputable def productSicFrame : Matrix ProductSicIndex TwoQubitBasis ℂ :=
  fun i a => tetraW i.1 a.1 * tetraW i.2 a.2

/-- Paired row coefficient for one entry of a two-qubit operator. -/
private noncomputable def pairedRow (i : ProductSicIndex)
    (a b : TwoQubitBasis) : ℂ :=
  productSicFrame i a * star (productSicFrame i b)

/-- The complex-valued expectation of the product SIC effect. For Hermitian
inputs its imaginary part vanishes. -/
noncomputable def productSicResponse
    (R : Matrix TwoQubitBasis TwoQubitBasis ℂ) (i : ProductSicIndex) : ℂ :=
  ∑ a, ∑ b, R a b * pairedRow i a b

private noncomputable def fourthKernel (a b c d : Fin 2) : ℂ :=
  (if a = b ∧ c = d then 1 else 0) + (if a = d ∧ c = b then 1 else 0)

private theorem productKernel (a b c d : TwoQubitBasis) :
    (∑ i, pairedRow i a b * pairedRow i c d) =
      fourthKernel a.1 b.1 c.1 d.1 * fourthKernel a.2 b.2 c.2 d.2 / 36 := by
  rw [Fintype.sum_prod_type]
  have hentry (i j : Fin 4) :
      pairedRow (i, j) a b * pairedRow (i, j) c d =
        ((tetraW i a.1 * star (tetraW i b.1)) * (tetraW i c.1 * star (tetraW i d.1))) *
        ((tetraW j a.2 * star (tetraW j b.2)) * (tetraW j c.2 * star (tetraW j d.2))) := by
    simp only [pairedRow, productSicFrame, StarMul.star_mul]
    ring
  simp_rw [hentry, ← Finset.mul_sum]
  rw [← Finset.sum_mul, tetraW_fourth_moment, tetraW_fourth_moment]
  unfold fourthKernel
  ring

private theorem response_sq_sum (R : Matrix TwoQubitBasis TwoQubitBasis ℂ) :
    (∑ i, productSicResponse R i ^ 2) =
      ∑ a, ∑ b, ∑ c, ∑ d, R a b * R c d * (∑ i, pairedRow i a b * pairedRow i c d) := by
  simp_rw [productSicResponse, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The first reduced matrix, from summing over the second-qubit basis. -/
noncomputable def marginalFirst (R : Matrix TwoQubitBasis TwoQubitBasis ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun a b => ∑ j, R (a, j) (b, j)

/-- The second reduced matrix, from summing over the first-qubit basis. -/
noncomputable def marginalSecond (R : Matrix TwoQubitBasis TwoQubitBasis ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun a b => ∑ j, R (j, a) (j, b)

private theorem productKernel_contract (R : Matrix TwoQubitBasis TwoQubitBasis ℂ)
    (a b : TwoQubitBasis) :
    (∑ c, ∑ d, R c d *
        (fourthKernel a.1 b.1 c.1 d.1 * fourthKernel a.2 b.2 c.2 d.2)) =
      (if a = b then R.trace else 0) +
        (if a.1 = b.1 then marginalSecond R b.2 a.2 else 0) +
        (if a.2 = b.2 then marginalFirst R b.1 a.1 else 0) + R b a := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  simp only [fourthKernel, Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply,
    marginalSecond, marginalFirst, Prod.mk.injEq]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;>
    simp [h₁, h₂, mul_ite, ite_and, Finset.sum_ite_eq, eq_comm]
  ring


theorem productSicFrame_isometry : productSicFrameᴴ * productSicFrame = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, productSicFrame,
    Fintype.sum_prod_type]
  have hentry (i j : Fin 4) :
      star (tetraW i a.1 * tetraW j a.2) * (tetraW i b.1 * tetraW j b.2) =
        (star (tetraW i a.1) * tetraW i b.1) * (star (tetraW j a.2) * tetraW j b.2) := by
    rw [StarMul.star_mul]
    ring
  simp_rw [hentry, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have h (x y : Fin 2) : (∑ i, star (tetraW i x) * tetraW i y) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) x y := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M x y) tetraW_conjTranspose_mul
  rw [h, h]
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;>
    simp [Matrix.one_apply, Prod.mk.injEq, h₁, h₂]

theorem productSicResponse_eq_diagonal (R : Matrix TwoQubitBasis TwoQubitBasis ℂ)
    (i : ProductSicIndex) :
    productSicResponse R i = (productSicFrame * R * productSicFrameᴴ) i i := by
  simp only [productSicResponse, pairedRow, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem productSicResponse_sum (R : Matrix TwoQubitBasis TwoQubitBasis ℂ) :
    (∑ i, productSicResponse R i) = R.trace := by
  simp_rw [productSicResponse_eq_diagonal]
  change (productSicFrame * R * productSicFrameᴴ).trace = R.trace
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, productSicFrame_isometry, one_mul]

theorem productSicResponse_im_zero (R : Matrix TwoQubitBasis TwoQubitBasis ℂ)
    (hR : Rᴴ = R) (i : ProductSicIndex) : (productSicResponse R i).im = 0 := by
  rw [productSicResponse_eq_diagonal]
  let A := productSicFrame * R * productSicFrameᴴ
  have hA : Aᴴ = A := by
    simp [A, hR, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hi := congrArg (fun M : Matrix ProductSicIndex ProductSicIndex ℂ => (M i i).im) hA
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hi
  linarith


set_option maxHeartbeats 1000000 in
/-- The exact collision identity for the product tetrahedral SIC. -/
theorem productSicResponse_collision (R : Matrix TwoQubitBasis TwoQubitBasis ℂ) :
    (∑ i, productSicResponse R i ^ 2) =
      (R.trace ^ 2 + (marginalFirst R * marginalFirst R).trace +
        (marginalSecond R * marginalSecond R).trace + (R * R).trace) / 36 := by
  rw [response_sq_sum]
  simp_rw [productKernel, div_eq_mul_inv]
  have hscalar (a b c d : TwoQubitBasis) :
      R a b * R c d *
          (fourthKernel a.1 b.1 c.1 d.1 * fourthKernel a.2 b.2 c.2 d.2 * (36 : ℂ)⁻¹) =
        R a b * (R c d *
          (fourthKernel a.1 b.1 c.1 d.1 * fourthKernel a.2 b.2 c.2 d.2)) * (36 : ℂ)⁻¹ := by
    ring
  simp_rw [hscalar, ← Finset.sum_mul, ← Finset.mul_sum, productKernel_contract]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, marginalFirst,
    marginalSecond, Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq]
  norm_num
  ring


/-- The marginal response is the total squared amplitude of its two
purifying components after applying the actual product analysis frame. -/
theorem productSicResponse_coefficientMarginal (V : Matrix TwoQubitBasis (Fin 2) ℂ)
    (i : ProductSicIndex) :
    (productSicResponse (coefficientMarginal V) i).re =
      ∑ c, Complex.normSq ((productSicFrame * V) i c) := by
  rw [productSicResponse_eq_diagonal]
  have hmul : productSicFrame * coefficientMarginal V * productSicFrameᴴ =
      (productSicFrame * V) * (productSicFrame * V)ᴴ := by
    simp [coefficientMarginal, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hmul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- The marginal has trace one whenever the purified coefficient vector has
squared norm one. -/
theorem coefficientMarginal_trace {α : Type*} [Fintype α] (V : Matrix α (Fin 2) ℂ) :
    (coefficientMarginal V).trace = (↑(∑ i, ∑ c, Complex.normSq (V i c)) : ℂ) := by
  simp only [coefficientMarginal, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_sum]


private theorem marginalFirst_trace (R : Matrix TwoQubitBasis TwoQubitBasis ℂ) :
    (marginalFirst R).trace = R.trace := by
  simp [marginalFirst, Matrix.trace, Fintype.sum_prod_type]

private theorem marginalSecond_trace (R : Matrix TwoQubitBasis TwoQubitBasis ℂ) :
    (marginalSecond R).trace = R.trace := by
  simp only [marginalSecond, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem marginalFirst_herm (R : Matrix TwoQubitBasis TwoQubitBasis ℂ)
    (hR : Rᴴ = R) : (marginalFirst R)ᴴ = marginalFirst R := by
  ext a b
  simp only [Matrix.conjTranspose_apply, marginalFirst, star_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun M : Matrix TwoQubitBasis TwoQubitBasis ℂ => M (a, j) (b, j)) hR

private theorem marginalSecond_herm (R : Matrix TwoQubitBasis TwoQubitBasis ℂ)
    (hR : Rᴴ = R) : (marginalSecond R)ᴴ = marginalSecond R := by
  ext a b
  simp only [Matrix.conjTranspose_apply, marginalSecond, star_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun M : Matrix TwoQubitBasis TwoQubitBasis ℂ => M (j, a) (j, b)) hR

/-- The exact centered-variance lower bound for the product SIC on the
two-qubit marginal of every normalized pure three-qubit state. -/
theorem productSic_gram_variance (V : Matrix TwoQubitBasis (Fin 2) ℂ)
    (hV : (coefficientMarginal V).trace = 1) :
    1 / 144 ≤ ∑ i, ((productSicResponse (coefficientMarginal V) i).re - 1 / 16) ^ 2 := by
  let R := coefficientMarginal V
  let p : ProductSicIndex → ℝ := fun i => (productSicResponse R i).re
  have hR : Rᴴ = R := rowGram_herm V
  have hA := qubit_purity_lower (marginalFirst R) (marginalFirst_herm R hR)
    ((marginalFirst_trace R).trans hV)
  have hB := qubit_purity_lower (marginalSecond R) (marginalSecond_herm R hR)
    ((marginalSecond_trace R).trans hV)
  have hAB := coefficientMarginal_purity_lower V hV
  have hNorm : ∑ i, p i = 1 := by
    simpa only [p, Complex.re_sum, Complex.one_re] using
      congrArg Complex.re ((productSicResponse_sum R).trans hV)
  have htrace : R.trace = 1 := hV
  have hreal (i : ProductSicIndex) : (productSicResponse R i ^ 2).re = p i ^ 2 := by
    rw [pow_two, Complex.mul_re, productSicResponse_im_zero R hR, zero_mul, sub_zero]
    simp only [p, pow_two]
  have hCollision : (∑ i, p i ^ 2) =
      (1 + (marginalFirst R * marginalFirst R).trace.re +
        (marginalSecond R * marginalSecond R).trace.re + (R * R).trace.re) / 36 := by
    have hc := congrArg Complex.re (productSicResponse_collision R)
    simp only [Complex.re_sum, hreal, htrace, one_pow, Complex.div_re, Complex.add_re,
      Complex.one_re, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat,
      mul_zero] at hc
    linarith
  exact thirdUseVariance_of_collision p hNorm _ _ _ hA hB hAB hCollision


end FixedMarginal
