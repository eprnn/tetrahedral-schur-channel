import FixedMarginal.CollectiveOrbit
import FixedMarginal.LocalTetraTwirl

/-! Classifying the complex monomial symmetries of the tetrahedral numerator. -/

open Matrix
open scoped BigOperators Matrix ComplexConjugate

namespace FixedMarginal
namespace CollectiveOrbitRigidity

private abbrev Four := Fin 4

private def edgeExponent : Four → Four → Four :=
  ![![0, 0, 0, 0], ![0, 0, 1, 3], ![0, 3, 0, 1], ![0, 1, 3, 0]]

private def phasePow : Four → ℂ := ![1, Complex.I, -1, -Complex.I]

private theorem phasePow_add (x y : Four) : phasePow (x + y) = phasePow x * phasePow y := by
  fin_cases x <;> fin_cases y
  all_goals
    first
    | change (1 : ℂ) = _
    | change Complex.I = _
    | change (-1 : ℂ) = _
    | change -Complex.I = _
  all_goals
    norm_num [phasePow, Complex.I_mul_I, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail]

private theorem phasePow_injective : Function.Injective phasePow := by
  intro x y
  fin_cases x <;> fin_cases y <;> intro h <;> first
  | rfl
  | have hr := congrArg Complex.re h
    try norm_num [phasePow, Matrix.cons_val_two, Matrix.cons_val_three] at hr
    all_goals
      have hi := congrArg Complex.im h
      norm_num [phasePow, Matrix.cons_val_two, Matrix.cons_val_three] at hi

private theorem edge_of_ne (i j : Four) (hij : i ≠ j) :
    tetraNumerator i j = phasePow (edgeExponent i j) := by
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl

private def orientation (a b c : Four) : Four :=
  edgeExponent a b + edgeExponent b c + edgeExponent c a

set_option maxRecDepth 10000 in
private theorem oriented_permutation :
    ∀ a b c d : Four, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d →
      orientation a b c = 1 →
      ∃ r : Fin 12, tetraTwirlPerm r 0 = a ∧ tetraTwirlPerm r 1 = b ∧
        tetraTwirlPerm r 2 = c ∧ tetraTwirlPerm r 3 = d := by
  decide +kernel

private theorem unit_mul_star {z : ℂ} (h : ‖z‖ = 1) :
    z * star z = 1 := by
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]

private theorem numerator_norm (i j : Four) (hij : i ≠ j) :
    ‖tetraNumerator i j‖ = 1 := by
  rw [edge_of_ne i j hij]
  generalize edgeExponent i j = x
  fin_cases x <;> simp [phasePow]

/-- Preserving the signed tetrahedral matrix by unit row phases forces one
of the twelve even permutations in the existing twirl table. -/
theorem tetraNumerator_permutation_classification
    (σ : Four → Four) (hσ : Function.Injective σ)
    (u : Four → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (hA : ∀ i j, tetraNumerator i j =
      u i * star (u j) * tetraNumerator (σ i) (σ j)) :
    ∃ r : Fin 12, σ = tetraTwirlPerm r := by
  have h01 : σ 0 ≠ σ 1 := fun h => (by decide : (0 : Four) ≠ 1) (hσ h)
  have h02 : σ 0 ≠ σ 2 := fun h => (by decide : (0 : Four) ≠ 2) (hσ h)
  have h03 : σ 0 ≠ σ 3 := fun h => (by decide : (0 : Four) ≠ 3) (hσ h)
  have h12 : σ 1 ≠ σ 2 := fun h => (by decide : (1 : Four) ≠ 2) (hσ h)
  have h13 : σ 1 ≠ σ 3 := fun h => (by decide : (1 : Four) ≠ 3) (hσ h)
  have h23 : σ 2 ≠ σ 3 := fun h => (by decide : (2 : Four) ≠ 3) (hσ h)
  have hor : orientation (σ 0) (σ 1) (σ 2) = 1 := by
    apply phasePow_injective
    rw [orientation, phasePow_add, phasePow_add, ← edge_of_ne _ _ h01,
      ← edge_of_ne _ _ h12, ← edge_of_ne _ _ h02.symm]
    calc
      _ = ((u 0 * star (u 0)) * (u 1 * star (u 1)) * (u 2 * star (u 2))) *
          (tetraNumerator (σ 0) (σ 1) * tetraNumerator (σ 1) (σ 2) *
            tetraNumerator (σ 2) (σ 0)) := by
        rw [unit_mul_star (hu 0), unit_mul_star (hu 1), unit_mul_star (hu 2)]
        ring
      _ = tetraNumerator 0 1 * tetraNumerator 1 2 * tetraNumerator 2 0 := by
        rw [hA 0 1, hA 1 2, hA 2 0]
        ring
      _ = _ := by change 1 * Complex.I * 1 = Complex.I; simp
  obtain ⟨r, h0, h1, h2, h3⟩ := oriented_permutation _ _ _ _
    ⟨h01, h02, h03, h12, h13, h23⟩ hor
  exact ⟨r, funext fun i => by
    fin_cases i <;> first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm⟩

/-- The row phases of the normalized representative, expressed in the signed gauge. -/
def monomialPhase (σ : Four → Four) (i : Four) : ℂ :=
  if i = 0 then 1 else star (tetraNumerator (σ i) (σ 0))

/-- The row phases of a monomial tetrahedral symmetry are determined by its
permutation and the phase of row zero. -/
theorem tetraNumerator_monomial_classification
    (σ : Four → Four) (hσ : Function.Injective σ)
    (u : Four → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (hA : ∀ i j, tetraNumerator i j =
      u i * star (u j) * tetraNumerator (σ i) (σ j)) :
    ∃ r : Fin 12, σ = tetraTwirlPerm r ∧
      ∀ i, u i = u 0 * monomialPhase (tetraTwirlPerm r) i := by
  obtain ⟨r, rfl⟩ := tetraNumerator_permutation_classification σ hσ u hu hA
  refine ⟨r, rfl, fun i => ?_⟩
  unfold monomialPhase
  by_cases hi : i = 0
  · simp [hi]
  · rw [if_neg hi]
    let a := tetraNumerator (tetraTwirlPerm r i) (tetraTwirlPerm r 0)
    have ha : a * star a = 1 := unit_mul_star
      (numerator_norm _ _ (fun h => hi (tetraTwirlPerm_injective r h)))
    have h1 : tetraNumerator i 0 = 1 := by
      fin_cases i <;> first | exact (hi rfl).elim | rfl
    have hfactor : 1 = u i * star (u 0) * a := h1.symm.trans (hA i 0)
    change u i = u 0 * star a
    calc
      u i = (u i * star (u 0) * a) * (u 0 * star a) := by
        rw [show (u i * star (u 0) * a) * (u 0 * star a) =
          u i * (u 0 * star (u 0)) * (a * star a) by ring, unit_mul_star (hu 0), ha]
        simp
      _ = _ := by rw [← hfactor, one_mul]

/-- Conjugation exchanges the third and fourth vertices in this gauge. -/
def tetraSwap : Equiv.Perm Four := Equiv.swap (2 : Four) 3

private theorem tetraSwap_table (i : Four) : tetraSwap i = ![0, 1, 3, 2] i := by
  fin_cases i <;> decide +kernel

private theorem numerator_star_swap (i j : Four) :
    star (tetraNumerator i j) = tetraNumerator (tetraSwap i) (tetraSwap j) := by
  rw [tetraSwap_table i, tetraSwap_table j]
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [tetraNumerator, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail]

private theorem numerator_transpose_star (i j : Four) :
    star (tetraNumerator i j) = tetraNumerator j i := by
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [tetraNumerator, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail]

private theorem tetraScale_ne_zero : tetraScale ≠ 0 := by
  unfold tetraScale
  exact Complex.ofReal_ne_zero.mpr (by positivity : (1 / Real.sqrt 3 : ℝ) ≠ 0)

theorem phaseMatrix_tetraNumerator :
    phaseMatrix tetraH = 1 + tetraNumerator := by
  have hscale : rootThree * tetraScale = 1 := by
    simp only [rootThree, tetraScale, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    exact_mod_cast mul_div_cancel₀ (1 : ℝ) (ne_of_gt (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ))))
  simp [phaseMatrix, tetraH, smul_smul, hscale]

theorem phaseMatrix_swap_transpose (i j : Four) :
    phaseMatrix tetraH i j = phaseMatrix tetraH (tetraSwap j) (tetraSwap i) := by
  rw [phaseMatrix_tetraNumerator]
  simp only [Matrix.add_apply, Matrix.one_apply, tetraSwap.injective.eq_iff]
  rw [← numerator_star_swap j i, numerator_transpose_star]
  simp [eq_comm]

private theorem tetraP_offdiag (i j : Four) (h : i ≠ j) :
    tetraP i j = ((1 / 2 : ℂ) * tetraScale) * tetraNumerator i j := by
  simp only [tetraP, tetraGram_offdiag i j h, tetraH, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- The conjugate Gram-preservation constraint determines the permutation
after the fixed conjugation-induced swap. -/
theorem tetraP_conjugate_monomial_classification (k : Four → Four) (hk : Function.Injective k)
    (u : Four → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (hP : ∀ i j, tetraP i j = u i * star (u j) * star (tetraP (k i) (k j))) :
    ∃ r : Fin 12, (fun i => tetraSwap (k i)) = tetraTwirlPerm r ∧
      ∀ i, u i = u 0 * monomialPhase (tetraTwirlPerm r) i := by
  let σ (i : Four) : Four := tetraSwap (k i)
  have hσ : Function.Injective σ := tetraSwap.injective.comp hk
  apply tetraNumerator_monomial_classification σ hσ u hu
  intro i j
  by_cases h : i = j
  · subst j
    rw [unit_mul_star (hu i), one_mul]
    have hdiag (a : Four) : tetraNumerator a a = 0 := by fin_cases a <;> rfl
    rw [hdiag, hdiag]
  · have hneq : k i ≠ k j := fun hEq => h (hk hEq)
    have hEq := hP i j
    rw [tetraP_offdiag _ _ h, tetraP_offdiag _ _ hneq, StarMul.star_mul, numerator_star_swap] at hEq
    have hreal : star ((1 / 2 : ℂ) * tetraScale) = (1 / 2 : ℂ) * tetraScale := by
      simp [tetraScale]
    rw [hreal] at hEq
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0) tetraScale_ne_zero)
    convert hEq using 1
    ring

private abbrev GI := Int × Int
private def gzero : GI := (0, 0)
private def gone : GI := (1, 0)
private def gi : GI := (0, 1)
private def gni : GI := (0, -1)
private def gadd (x y : GI) : GI := (x.1 + y.1, x.2 + y.2)
private def gmul (x y : GI) : GI := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def gconj (x : GI) : GI := (x.1, -x.2)
private def gA : Four → Four → GI :=
  ![![gzero, gone, gone, gone],
    ![gone, gzero, gi, gni],
    ![gone, gni, gzero, gi],
    ![gone, gi, gni, gzero]]

private def gId (i j : Four) : GI := if i = j then gone else gzero

private def toC (x : GI) : ℂ := ⟨x.1, x.2⟩

@[simp] private theorem toC_add (x y : GI) : toC (gadd x y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC, gadd]

@[simp] private theorem toC_mul (x y : GI) : toC (gmul x y) = toC x * toC y := by
  apply Complex.ext <;> simp [toC, gmul, Complex.mul_re, Complex.mul_im]

@[simp] private theorem toC_conj (x : GI) : toC (gconj x) = star (toC x) := by
  apply Complex.ext <;> simp [toC, gconj]

@[simp] private theorem toC_A (i j : Four) : toC (gA i j) = tetraNumerator i j := by
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [gA, tetraNumerator, toC, gzero, gone, gi, gni]

@[simp] private theorem toC_Id (i j : Four) : toC (gId i j) = (1 : Matrix Four Four ℂ) i j := by
  by_cases h : i = j <;> simp [gId, gone, gzero, h, toC, Matrix.one_apply] <;>
    apply Complex.ext <;> simp


private def gMonomial (r : Fin 12) (i : Four) : GI :=
  if i = 0 then gone else gconj (gA (tetraTwirlPerm r i) (tetraTwirlPerm r 0))

@[simp] private theorem toC_monomial (r : Fin 12) (i : Four) :
    toC (gMonomial r i) = monomialPhase (tetraTwirlPerm r) i := by
  by_cases h : i = 0
  · simp only [gMonomial, monomialPhase, h, if_true, toC, gone]
    apply Complex.ext <;> norm_num
  · simp [gMonomial, monomialPhase, h]

private def gOrbitPhase (r : Fin 12) (i j : Four) : GI :=
  gmul (gMonomial r i) (gadd (gId (tetraTwirlPerm r i) (tetraSwap j))
    (gA (tetraTwirlPerm r i) (tetraSwap j)))

set_option maxHeartbeats 0 in
private theorem gOrbitPhase_correct (r : Fin 12) (i j : Four) :
    toC (gOrbitPhase r i j) = tetraCollectivePhase r (i, j) := by
  fin_cases r <;> fin_cases i <;> fin_cases j <;> rfl

/-- The monomial formula produces exactly the existing twelve orbit vectors. -/
theorem tetraCollectivePhase_monomial (r : Fin 12) (i j : Four) :
    tetraCollectivePhase r (i, j) = monomialPhase (tetraTwirlPerm r) i *
      phaseMatrix tetraH (tetraTwirlPerm r i) (tetraSwap j) := by
  rw [← gOrbitPhase_correct, phaseMatrix_tetraNumerator]
  simp [gOrbitPhase]

#print axioms tetraNumerator_monomial_classification
#print axioms tetraP_conjugate_monomial_classification
#print axioms tetraCollectivePhase_monomial

end CollectiveOrbitRigidity
end FixedMarginal
