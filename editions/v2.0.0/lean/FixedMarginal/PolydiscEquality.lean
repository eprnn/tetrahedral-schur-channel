import FixedMarginal.Polydisc
import FixedMarginal.FrameBound

open scoped BigOperators Matrix

namespace FixedMarginal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem midpoint_norm_sq (a b : ℂ) :
    ‖a+b‖^2 + ‖a-b‖^2 = 2*‖a‖^2 + 2*‖b‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- A maximizer in the closed polydisc is flat when the Hermitian projection has
strictly positive diagonal. An interior coordinate permits opposite feasible
perturbations, whose mean squared output norm strictly increases. -/
theorem projection_polydisc_eq_of_positive_diagonal
    (P : Matrix ι ι ℂ) (hP : Pᴴ = P) (hIdem : P*P = P)
    (hdiag : ∀ i, 0 < (P i i).re) (c : ℝ)
    (hphase : ∀ w : ι → ℂ, (∀ i, ‖w i‖ = 1) → (star w ⬝ᵥ P *ᵥ w).re ≤ c)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (heq : (star z ⬝ᵥ P *ᵥ z).re = c) :
    ∀ i, ‖z i‖ = 1 := by
  let q : (ι → ℂ) → ℝ := fun w => ∑ j, ‖(P *ᵥ w) j‖ ^ 2
  have hq (w : ι → ℂ) : (star w ⬝ᵥ P *ᵥ w).re = q w := by
    simpa only [hP, hIdem, q] using gram_quadratic_eq P w
  have hbound (u : ι → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1) : q u ≤ c := by
    obtain ⟨w, hw, huw⟩ := polydisc_le_phase P.mulVecLin u hu
    exact (show q u ≤ q w from by simpa only [q, Matrix.mulVecLin_apply] using huw).trans
      (by rw [← hq]; exact hphase w hw)
  intro i
  by_contra hne
  have hi : ‖z i‖ < 1 := lt_of_le_of_ne (hz i) hne
  let e : ℝ := (1 - ‖z i‖)/2
  have he : 0 < e := by dsimp [e]; linarith
  let v : ι → ℂ := Pi.single i (e : ℂ)
  have hv (j : ι) : ‖z j‖ + ‖v j‖ ≤ 1 := by
    by_cases hj : j = i
    · subst j
      simp only [v, Pi.single_eq_same, Complex.norm_real, Real.norm_of_nonneg he.le]
      dsimp [e]
      linarith
    · simpa [v, Pi.single_eq_of_ne hj] using hz j
  have hp (j : ι) : ‖(z+v) j‖ ≤ 1 := (norm_add_le (z j) (v j)).trans (hv j)
  have hm (j : ι) : ‖(z-v) j‖ ≤ 1 := (norm_sub_le (z j) (v j)).trans (hv j)
  have hne' : (P *ᵥ v) i ≠ 0 := by
    have hPii : P i i ≠ 0 := by
      intro hzero
      have hpos := hdiag i
      simp only [hzero, Complex.zero_re, lt_self_iff_false] at hpos
    simpa [v, Matrix.mulVec_single, Matrix.col] using
      mul_ne_zero hPii (Complex.ofReal_ne_zero.mpr he.ne')
  have hstrict : 0 < q v := by
    have hle : ‖(P *ᵥ v) i‖^2 ≤ q v :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖(P *ᵥ v) j‖) (Finset.mem_univ i)
    exact (pow_pos (norm_pos_iff.mpr hne') 2).trans_le hle
  have hmid : q (z+v) + q (z-v) = 2*q z + 2*q v := by
    simp only [q, Matrix.mulVec_add, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply,
      ← Finset.sum_add_distrib, Finset.mul_sum, midpoint_norm_sq]
  have hplus := hbound (z+v) hp
  have hminus := hbound (z-v) hm
  rw [hq] at heq
  linarith

/-- A unitary row with a unit-modulus diagonal entry has no off-diagonal entries. -/
theorem unitary_off_diagonal_eq_zero (U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1)
    (hflat : ∀ i, ‖U i i‖ = 1) (i j : ι) (hij : i ≠ j) : U i j = 0 := by
  have hrow := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hU
  change ((U * Uᴴ) i i).re = ((1 : Matrix ι ι ℂ) i i).re at hrow
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    Complex.mul_conj', Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re,
    Matrix.one_apply_eq, Complex.one_re] at hrow
  have hsplit := Finset.sum_erase_add (s := Finset.univ) (fun k => ‖U i k‖^2)
    (Finset.mem_univ i)
  rw [hrow] at hsplit
  simp only [hflat, one_pow] at hsplit
  have hle : ‖U i j‖^2 ≤ ∑ k ∈ Finset.univ.erase i, ‖U i k‖^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖U i k‖)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (U i j)])

theorem unitary_diagonal_projection_eq
    (P : Matrix ι ι ℂ) (hP : Pᴴ = P) (hIdem : P*P = P)
    (hdiag : ∀ i, 0 < (P i i).re) (c : ℝ)
    (hphase : ∀ w : ι → ℂ, (∀ i, ‖w i‖ = 1) → (star w ⬝ᵥ P *ᵥ w).re ≤ c)
    (U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1)
    (heq : let d := fun i => U i i; (star d ⬝ᵥ P *ᵥ d).re = c) :
    (∀ i, ‖U i i‖ = 1) ∧ (∀ i j, i ≠ j → U i j = 0) := by
  have hflat := projection_polydisc_eq_of_positive_diagonal P hP hIdem hdiag c hphase
    (fun i => U i i) (unitary_diagonal_norm_le_one U hU) heq
  exact ⟨hflat, unitary_off_diagonal_eq_zero U hU hflat⟩

/-- Equality at the tetrahedral quadratic ceiling forces a diagonal unitary. -/
theorem tetraP_unitary_diagonal_eq (U : Matrix (Fin 4) (Fin 4) ℂ) (hU : U * Uᴴ = 1)
    (heq : let d := fun i => U i i; (star d ⬝ᵥ tetraP *ᵥ d).re = 2 + Real.sqrt 3) :
    (∀ i, ‖U i i‖ = 1) ∧ (∀ i j, i ≠ j → U i j = 0) := by
  apply unitary_diagonal_projection_eq tetraP tetraP_herm tetraP_sq _ _ _ U hU heq
  · intro i
    rw [tetraP_diag]
    norm_num
  · intro w hw
    rw [← tetraW_gram]
    have h := gram_quadratic_eq tetraWᴴ w
    rw [Matrix.conjTranspose_conjTranspose] at h
    rw [h]
    exact tetraW_flat_norm_sq_le w hw

#print axioms unitary_diagonal_projection_eq
#print axioms tetraP_unitary_diagonal_eq

end FixedMarginal
