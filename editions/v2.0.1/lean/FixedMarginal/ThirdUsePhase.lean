import FixedMarginal.Tetrahedron
import FixedMarginal.Threshold
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.LinearCombination

open scoped BigOperators Matrix Kronecker

namespace FixedMarginal

set_option maxRecDepth 3000

abbrev ThirdUseIndex := Fin 4 × Fin 4 × Fin 4

private abbrev GI := Int × Int

private def addGI (x y : GI) : GI := (x.1 + y.1, x.2 + y.2)
private def mulGI (x y : GI) : GI := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def conjGI (x : GI) : GI := (x.1, -x.2)

private def sumGI : {n : ℕ} → (Fin n → GI) → GI
  | 0, _ => (0, 0)
  | _ + 1, f => addGI (f 0) (sumGI (fun j => f j.succ))

private def sumThirdGI (f : ThirdUseIndex → GI) : GI :=
  sumGI (fun i => sumGI (fun j => sumGI (fun k => f (i, j, k))))

private def numeratorGI : Matrix (Fin 4) (Fin 4) GI :=
  !![(0, 0), (1, 0), (1, 0), (1, 0);
     (1, 0), (0, 0), (0, 1), (0, -1);
     (1, 0), (0, -1), (0, 0), (0, 1);
     (1, 0), (0, 1), (0, -1), (0, 0)]

/-- Same residue rule and row-major order as the fourth-root GHZ probe. -/
private def phaseGI (x : ThirdUseIndex) : GI :=
  if x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2 = 0 then (1, 0)
  else ![(1, 0), (0, -1), (0, 1)]
    ⟨(x.1.val + x.2.1.val + x.2.2.val) % 3, Nat.mod_lt _ (by decide)⟩

private def actGI (active : Bool) (i : Fin 4) (f : Fin 4 → GI) : GI :=
  if active then sumGI fun j => if i = j then (0, 0) else mulGI (numeratorGI i j) (f j)
  else f i

private def energyGI (a b c : Bool) : GI :=
  sumThirdGI (fun x => mulGI (conjGI (phaseGI x))
    (actGI a x.1 fun i => actGI b x.2.1 fun j => actGI c x.2.2 fun k => phaseGI (i, j, k)))

private def energyByCount (a b c : Bool) : ℕ :=
  a.toNat + b.toNat + c.toNat

private def energyValue (a b c : Bool) : GI :=
  match energyByCount a b c with
  | 0 => (64, 0)
  | 1 => (96, 0)
  | 2 => (180, 0)
  | _ => (288, 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem energyCertificate : ∀ a b c, energyGI a b c = energyValue a b c := by
  decide

private theorem unitCertificate :
    ∀ x : ThirdUseIndex, mulGI (phaseGI x) (conjGI (phaseGI x)) = (1, 0) := by
  decide

private def toC (x : GI) : ℂ := ⟨x.1, x.2⟩

@[simp] private theorem toC_add (x y : GI) : toC (addGI x y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC, addGI]

@[simp] private theorem toC_mul (x y : GI) : toC (mulGI x y) = toC x * toC y := by
  apply Complex.ext <;> simp [toC, mulGI, Complex.mul_re, Complex.mul_im]

@[simp] private theorem toC_conj (x : GI) : toC (conjGI x) = star (toC x) := by
  apply Complex.ext <;> simp [toC, conjGI]

@[simp] private theorem toC_sum {n : ℕ} (f : Fin n → GI) :
    toC (sumGI f) = ∑ r, toC (f r) := by
  induction n with
  | zero => apply Complex.ext <;> simp [sumGI, toC]
  | succ n ih => rw [Fin.sum_univ_succ]; simp [sumGI, ih]

@[simp] private theorem toC_sumThird (f : ThirdUseIndex → GI) :
    toC (sumThirdGI f) = ∑ r, toC (f r) := by
  simp [sumThirdGI, Fintype.sum_prod_type]

private theorem numeratorGI_toC (i j : Fin 4) : toC (numeratorGI i j) = tetraNumerator i j := by
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [numeratorGI, tetraNumerator, toC]

def thirdUsePhase (x : ThirdUseIndex) : ℂ := toC (phaseGI x)

theorem thirdUsePhase_unit (x : ThirdUseIndex) : ‖thirdUsePhase x‖ = 1 := by
  have h := congrArg toC (unitCertificate x)
  simp only [toC_mul, toC_conj] at h
  change thirdUsePhase x * star (thirdUsePhase x) = toC (1, 0) at h
  rw [Complex.star_def, Complex.mul_conj] at h
  have hr := congrArg Complex.re h
  have hs : Complex.normSq (thirdUsePhase x) = 1 := by simpa [toC] using hr
  rw [Complex.normSq_eq_norm_sq] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).1 (hs.trans (one_pow 2).symm)

private def mask (b : Bool) : PhaseMatrix := if b then tetraNumerator else 1

private theorem diag_numeratorGI (i : Fin 4) : numeratorGI i i = (0, 0) := by
  fin_cases i <;> rfl

@[simp] private theorem actGI_toC (b : Bool) (i : Fin 4) (f : Fin 4 → GI) :
    toC (actGI b i f) = ∑ j, mask b i j * toC (f j) := by
  cases b
  · simp [actGI, mask, Matrix.one_apply]
  · simp only [actGI, ↓reduceIte, toC_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j
      simp [toC, mask, ← numeratorGI_toC, diag_numeratorGI]
      apply Complex.ext <;> simp
    · simp [h, mask, numeratorGI_toC]

/-- Unnormalized quadratic evaluation on a triple of Schur symbols. -/
noncomputable def thirdUseEnergy (M N L : PhaseMatrix) : ℂ :=
  ∑ x : ThirdUseIndex, ∑ y : ThirdUseIndex,
    (star (thirdUsePhase x) * thirdUsePhase y) *
      (M x.1 y.1 * (N x.2.1 y.2.1 * L x.2.2 y.2.2))

set_option maxHeartbeats 1000000 in
private theorem energy_mask (a b c : Bool) :
    thirdUseEnergy (mask a) (mask b) (mask c) = toC (energyValue a b c) := by
  have h := congrArg toC (energyCertificate a b c)
  simp only [energyGI, toC_sumThird, toC_mul, toC_conj, actGI_toC] at h
  rw [← h]
  simp only [thirdUseEnergy, thirdUsePhase, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  ring

private noncomputable def phaseEval : Matrix ThirdUseIndex ThirdUseIndex ℂ →ₗ[ℂ] ℂ where
  toFun M := ∑ x, ∑ y, (star (thirdUsePhase x) * thirdUsePhase y) * M x y
  map_add' M N := by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' t M := by
    simp [Finset.mul_sum, mul_left_comm]

private theorem phaseEval_kron (M N L : PhaseMatrix) :
    phaseEval (M ⊗ₖ (N ⊗ₖ L)) = thirdUseEnergy M N L := rfl

@[simp] private theorem toC_int (n : Int) : toC (n, 0) = (n : ℂ) := by
  apply Complex.ext <;> simp [toC]

private theorem energy_polynomial (t : ℂ) :
    phaseEval ((1 + t • tetraNumerator) ⊗ₖ
      ((1 + t • tetraNumerator) ⊗ₖ (1 + t • tetraNumerator))) =
      64 + 288 * t + 540 * t ^ 2 + 288 * t ^ 3 := by
  have h000 := energy_mask false false false
  have h001 := energy_mask false false true
  have h010 := energy_mask false true false
  have h011 := energy_mask false true true
  have h100 := energy_mask true false false
  have h101 := energy_mask true false true
  have h110 := energy_mask true true false
  have h111 := energy_mask true true true
  norm_num [mask, energyValue, energyByCount] at h000 h001 h010 h011 h100 h101 h110 h111
  simp only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker,
    Matrix.kronecker_smul, map_add, map_smul, smul_eq_mul, phaseEval_kron,
    h000, h001, h010, h011, h100, h101, h110, h111]
  ring

/-- Normalized overlap of the explicit fourth-root table with the three-copy SIC projector. -/
theorem thirdUsePhase_overlap :
    (1 / 64 : ℂ) * thirdUseEnergy tetraP tetraP tetraP = (61 + 32 * rootThree) / 128 := by
  have hs : rootThree ^ 2 = 3 := by
    simp only [rootThree, ← Complex.ofReal_pow]
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hh : tetraScale = rootThree / 3 := by
    have hn : (Real.sqrt 3 : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num))
    have hr : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [tetraScale, Complex.ofReal_div, Complex.ofReal_one]
    change 1 / rootThree = rootThree / 3
    field_simp [show rootThree ≠ 0 from hr]
    linear_combination -hs
  rw [← phaseEval_kron]
  simp only [tetraP, tetraGram, tetraH, Matrix.smul_kronecker, Matrix.kronecker_smul,
    map_smul, smul_eq_mul, energy_polynomial, hh]
  linear_combination (15 / 128 + rootThree / 48) * hs

/-- The same overlap displayed as the double sum with the concrete Kronecker symbol. -/
theorem thirdUsePhase_kron_overlap :
    (1 / 64 : ℂ) * (∑ x : ThirdUseIndex, ∑ y : ThirdUseIndex,
      (star (thirdUsePhase x) * thirdUsePhase y) *
        (tetraP ⊗ₖ (tetraP ⊗ₖ tetraP)) x y) =
      (61 + 32 * rootThree) / 128 := thirdUsePhase_overlap

end FixedMarginal
