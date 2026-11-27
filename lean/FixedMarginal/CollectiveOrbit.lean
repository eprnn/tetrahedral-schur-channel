import FixedMarginal.Tetrahedron
import FixedMarginal.Threshold
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.LinearCombination

open scoped BigOperators Matrix Kronecker

namespace FixedMarginal

private abbrev GI := Int × Int

private def gp : GI := (1, 0)
private def gn : GI := (-1, 0)
private def gi : GI := (0, 1)
private def gni : GI := (0, -1)
private def gz : GI := (0, 0)
private def ga (x y : GI) : GI := (x.1 + y.1, x.2 + y.2)
private def gm (x y : GI) : GI := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def gc (x : GI) : GI := (x.1, -x.2)
private def gs (k : Int) (x : GI) : GI := (k * x.1, k * x.2)

private def gunivSum : {n : ℕ} → (Fin n → GI) → GI
  | 0, _ => gz
  | _ + 1, f => ga (f 0) (gunivSum (fun j => f j.succ))

private def gmatrix : Matrix (Fin 4) (Fin 4) GI :=
  !![gz, gp, gp, gp;
     gp, gz, gi, gni;
     gp, gni, gz, gi;
     gp, gi, gni, gz]

/-- Gaussian-integer phase tables from the one-sided orbit of B = (I+A)J.
J swaps coordinates 2 and 3, numbered from zero. The tables follow lexicographic
order of the preserving permutations in the explicit orbit construction. -/
private def orbitTables : Fin 12 → Matrix (Fin 4) (Fin 4) GI :=
  ![!![gp, gp, gp, gp;
      gp, gp, gni, gi;
      gp, gni, gi, gp;
      gp, gi, gp, gni],
    !![gp, gp, gp, gp;
      gp, gni, gi, gp;
      gp, gi, gp, gni;
      gp, gp, gni, gi],
    !![gp, gp, gp, gp;
      gp, gi, gp, gni;
      gp, gp, gni, gi;
      gp, gni, gi, gp],
    !![gp, gp, gni, gi;
      gp, gp, gp, gp;
      gni, gp, gni, gn;
      gi, gp, gn, gi],
    !![gp, gp, gni, gi;
      gi, gp, gn, gi;
      gp, gp, gp, gp;
      gni, gp, gni, gn],
    !![gp, gp, gni, gi;
      gni, gp, gni, gn;
      gi, gp, gn, gi;
      gp, gp, gp, gp],
    !![gp, gni, gi, gp;
      gp, gp, gp, gp;
      gni, gni, gn, gp;
      gi, gn, gi, gp],
    !![gp, gni, gi, gp;
      gni, gni, gn, gp;
      gi, gn, gi, gp;
      gp, gp, gp, gp],
    !![gp, gni, gi, gp;
      gi, gn, gi, gp;
      gp, gp, gp, gp;
      gni, gni, gn, gp],
    !![gp, gi, gp, gni;
      gp, gp, gp, gp;
      gni, gn, gp, gni;
      gi, gi, gp, gn],
    !![gp, gi, gp, gni;
      gi, gi, gp, gn;
      gp, gp, gp, gp;
      gni, gn, gp, gni],
    !![gp, gi, gp, gni;
      gni, gn, gp, gni;
      gi, gi, gp, gn;
      gp, gp, gp, gp]]

private def gd (i j : Fin 4) : GI := if i = j then gp else gz

private def gtarget (i j k l : Fin 4) : GI :=
  ga (ga (gs 12 (gm (gd i k) (gd j l)))
      (gs 6 (ga (gm (gmatrix i k) (gd j l)) (gm (gd i k) (gmatrix j l)))))
    (gs 4 (gm (gmatrix i k) (gmatrix j l)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem orbitEntryCertificate :
    ∀ i j k l : Fin 4,
      gunivSum (fun r => gm (orbitTables r i j) (gc (orbitTables r k l))) =
        gtarget i j k l := by
  decide

set_option maxRecDepth 10000 in
private theorem orbitNormCertificate :
    ∀ (r : Fin 12) (i j : Fin 4),
      gm (orbitTables r i j) (gc (orbitTables r i j)) = gp := by
  decide

private def gToC (x : GI) : ℂ := ⟨x.1, x.2⟩

@[simp] private theorem gToC_add (x y : GI) : gToC (ga x y) = gToC x + gToC y := by
  apply Complex.ext <;> simp [gToC, ga]

@[simp] private theorem gToC_mul (x y : GI) : gToC (gm x y) = gToC x * gToC y := by
  apply Complex.ext <;> simp [gToC, gm, Complex.mul_re, Complex.mul_im]

@[simp] private theorem gToC_conj (x : GI) : gToC (gc x) = star (gToC x) := by
  apply Complex.ext <;> simp [gToC, gc]

@[simp] private theorem gToC_scale (k : Int) (x : GI) : gToC (gs k x) = (k : ℂ) * gToC x := by
  apply Complex.ext <;> simp [gToC, gs, Complex.mul_re, Complex.mul_im]

@[simp] private theorem gToC_sum {n : ℕ} (f : Fin n → GI) :
    gToC (gunivSum f) = ∑ r, gToC (f r) := by
  induction n with
  | zero => apply Complex.ext <;> simp [gunivSum, gToC, gz]
  | succ n ih => rw [Fin.sum_univ_succ]; simp [gunivSum, ih]

@[simp] private theorem gToC_delta (i j : Fin 4) :
    gToC (gd i j) = (1 : Matrix (Fin 4) (Fin 4) ℂ) i j := by
  by_cases h : i = j <;> simp [gd, gp, gz, h, gToC, Matrix.one_apply]
  all_goals apply Complex.ext <;> simp

@[simp] private theorem gToC_matrix (i j : Fin 4) :
    gToC (gmatrix i j) = tetraNumerator i j := by
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [gmatrix, tetraNumerator, gToC, gz, gp, gi, gni]

/-- The twelve unimodular vectors, using the row-major pair indexing of the Kronecker product. -/
def tetraCollectivePhase (r : Fin 12) (x : Fin 4 × Fin 4) : ℂ :=
  gToC (orbitTables r x.1 x.2)

/-- The identity permutation gives the Bell seed `(I + A)J`, where `J` swaps 2 and 3. -/
theorem tetraCollectivePhase_seed (i j : Fin 4) :
    tetraCollectivePhase 0 (i, j) =
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) + tetraNumerator) i
        (Equiv.swap (2 : Fin 4) 3 j) := by
  have hswap : ∀ k : Fin 4, Equiv.swap (2 : Fin 4) 3 k = ![0, 1, 3, 2] k := by
    decide
  rw [hswap]
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [tetraCollectivePhase, orbitTables, tetraNumerator,
      Matrix.one_apply, gToC, gp, gi, gni, Fin.ext_iff,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

theorem tetraCollectivePhase_unit (r : Fin 12) (x : Fin 4 × Fin 4) :
    ‖tetraCollectivePhase r x‖ = 1 := by
  have h := congrArg gToC (orbitNormCertificate r x.1 x.2)
  simp only [gToC_mul, gToC_conj] at h
  change tetraCollectivePhase r x * star (tetraCollectivePhase r x) = gToC gp at h
  rw [Complex.star_def, Complex.mul_conj] at h
  have hr := congrArg Complex.re h
  have hs : Complex.normSq (tetraCollectivePhase r x) = 1 := by
    simpa [gToC, gp] using hr
  rw [Complex.normSq_eq_norm_sq] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).1 (hs.trans (one_pow 2).symm)

/-- Exact unnormalized Gaussian-integer outer sum of the twelve phase vectors. -/
theorem tetraCollectivePhase_outer_sum :
    (fun x y => ∑ r, tetraCollectivePhase r x * star (tetraCollectivePhase r y) :
      Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) =
      (12 : ℂ) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ 1) +
      (6 : ℂ) • (tetraNumerator ⊗ₖ 1 + 1 ⊗ₖ tetraNumerator) +
      (4 : ℂ) • (tetraNumerator ⊗ₖ tetraNumerator) := by
  ext x y
  obtain ⟨i, j⟩ := x
  obtain ⟨k, l⟩ := y
  let I₄ : Matrix (Fin 4) (Fin 4) ℂ := 1
  have h := congrArg gToC (orbitEntryCertificate i j k l)
  change (∑ r, tetraCollectivePhase r (i, j) * star (tetraCollectivePhase r (k, l))) =
    12 * (I₄ i k * I₄ j l) + 6 * (tetraNumerator i k * I₄ j l + I₄ i k * tetraNumerator j l) +
      4 * (tetraNumerator i k * tetraNumerator j l)
  simpa [tetraCollectivePhase, gtarget] using h

/-- The uniform mixture is supported on the two equal-projector sectors. -/
theorem tetraCollectivePhase_sector_identity :
    (fun x y => ∑ r, (1 / 12 : ℂ) *
      (tetraCollectivePhase r x * star (tetraCollectivePhase r y)) :
      Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) =
      (2 + rootThree) • (tetraP ⊗ₖ tetraP) +
      (2 - rootThree) • ((1 - tetraP) ⊗ₖ (1 - tetraP)) := by
  have hs : rootThree ^ 2 = 3 := by
    simp only [rootThree, ← Complex.ofReal_pow]
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hscale : rootThree * tetraScale = 1 := by
    have hn := ne_of_gt (Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num))
    simp only [rootThree, tetraScale, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    norm_cast
    field_simp
  have hn : tetraNumerator = rootThree • tetraH := by
    rw [tetraH, smul_smul, hscale, one_smul]
  ext x y
  obtain ⟨i, j⟩ := x
  obtain ⟨k, l⟩ := y
  simp only [← Finset.mul_sum]
  have h := congrFun (congrFun tetraCollectivePhase_outer_sum (i, j)) (k, l)
  rw [h, hn]
  let I₄ : Matrix (Fin 4) (Fin 4) ℂ := 1
  let a := I₄ i k
  let b := I₄ j l
  let x := tetraH i k
  let y := tetraH j l
  change (1 / 12 : ℂ) *
    (12 * (a * b) + 6 * (rootThree * x * b + a * (rootThree * y)) +
      4 * ((rootThree * x) * (rootThree * y))) =
    (2 + rootThree) * ((1 / 2 * (a + x)) * (1 / 2 * (b + y))) +
      (2 - rootThree) * ((a - 1 / 2 * (a + x)) * (b - 1 / 2 * (b + y)))
  linear_combination (x * y / 3) * hs

end FixedMarginal
