import FixedMarginal.SaturatedCube
import FixedMarginal.SaturatedSlice
import FixedMarginal.SaturatedSeparation
import Mathlib.Tactic.LinearCombination

/-! The measured sector laws of physical flat phase tables. -/

open scoped Matrix Kronecker BigOperators

namespace FixedMarginal.SaturatedChannelBridge

open Matrix SaturatedCube SaturatedEquality SaturatedSeparation

abbrev Index := Fin 4 × Fin 4 × Fin 4
abbrev FourMatrix := Matrix (Fin 4) (Fin 4) ℂ
abbrev CubeMatrix := Matrix Index Index ℂ

private def flatten (z : ComplexCube) : Index → ℂ := fun x => z x.1 x.2.1 x.2.2

private noncomputable def localProjection (b : Fin 2) : FourMatrix :=
  if b = 0 then tetraP else 1 - tetraP

/-- The eight actual product projections in Choi coefficient coordinates. -/
noncomputable def sectorProjection (s : Sector) : CubeMatrix :=
  localProjection (s 0) ⊗ₖ (localProjection (s 1) ⊗ₖ localProjection (s 2))

/-- Normalized expectation in the flat phase vector divided by eight. -/
noncomputable def cubeExpectation (z : ComplexCube) (M : CubeMatrix) : ℝ :=
  ((star (flatten z) ⬝ᵥ M *ᵥ flatten z).re) / 64

noncomputable def phaseSector (z : ComplexCube) (s : Sector) : ℝ :=
  cubeExpectation z (sectorProjection s)

private def sectorEquiv : (Fin 2 × Fin 2 × Fin 2) ≃ Sector where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun s := (s 0, s 1, s 2)
  left_inv x := by rcases x with ⟨a,b,c⟩; rfl
  right_inv s := by funext i; fin_cases i <;> rfl

private theorem sectorSum {R : Type*} [AddCommMonoid R] (f : Sector → R) :
    ∑ s, f s = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f ![a,b,c] := by
  rw [← Equiv.sum_comp sectorEquiv f]
  simp only [Fintype.sum_prod_type, sectorEquiv, Equiv.coe_fn_mk]

private theorem cubeExpectation_sum {R : Type*} [Fintype R] (z : ComplexCube)
    (M : R → CubeMatrix) :
    cubeExpectation z (∑ s, M s) = ∑ s, cubeExpectation z (M s) := by
  simp only [cubeExpectation, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Finset.sum_div]

private theorem phaseSector_total (z : ComplexCube) (hz : ∀ i j k, ‖z i j k‖ = 1) :
    ∑ s, phaseSector z s = 1 := by
  change (∑ s, cubeExpectation z (sectorProjection s)) = 1
  rw [← cubeExpectation_sum]
  have hmat : ∑ s, sectorProjection s = (1 : CubeMatrix) := by
    rw [sectorSum]
    ext i j
    have hid : (1 : CubeMatrix) =
        (1 : FourMatrix) ⊗ₖ ((1 : FourMatrix) ⊗ₖ (1 : FourMatrix)) := by simp
    rw [hid]
    simp [Fin.sum_univ_two, sectorProjection, localProjection, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.ext_iff, mul_ite, ite_and]
    split_ifs <;> ring
  rw [hmat]
  norm_num [cubeExpectation, Matrix.one_mulVec, dotProduct, Pi.star_apply,
    RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, flatten, hz, Fintype.card_prod]


/-- A marginal uses tetraP on the selected factor and identity elsewhere. -/
private noncomputable def marginalProjection (i : Fin 3) : CubeMatrix :=
  ![tetraP ⊗ₖ ((1 : FourMatrix) ⊗ₖ (1 : FourMatrix)),
    (1 : FourMatrix) ⊗ₖ (tetraP ⊗ₖ (1 : FourMatrix)),
    (1 : FourMatrix) ⊗ₖ ((1 : FourMatrix) ⊗ₖ tetraP)] i

private theorem phaseSector_contrast (z : ComplexCube) (i : Fin 3) :
    contrast (phaseSector z) i = cubeExpectation z (marginalProjection i) := by
  classical
  have he (s : Sector) : (if s i = 0 then phaseSector z s else 0) =
      cubeExpectation z (if s i = 0 then sectorProjection s else 0) := by
    split <;> simp [phaseSector, cubeExpectation]
  unfold contrast
  simp_rw [he, ← cubeExpectation_sum]
  congr 1
  rw [sectorSum]
  ext x y
  fin_cases i <;>
    simp [Fin.sum_univ_two, sectorProjection, marginalProjection, localProjection,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff, mul_ite, ite_mul] <;>
    split_ifs <;> (first | contradiction | tauto | ring)


/-- A two-site marginal uses identity on the omitted factor. -/
private noncomputable def pairProjection (i : Fin 3) : CubeMatrix :=
  ![(1 : FourMatrix) ⊗ₖ (tetraP ⊗ₖ tetraP),
    tetraP ⊗ₖ ((1 : FourMatrix) ⊗ₖ tetraP),
    tetraP ⊗ₖ (tetraP ⊗ₖ (1 : FourMatrix))] i

private theorem phaseSector_pair (z : ComplexCube) (i : Fin 3) :
    pair (phaseSector z) i = cubeExpectation z (pairProjection i) := by
  classical
  have he (s : Sector) : (if ∀ j : Fin 3, j ≠ i → s j = 0 then phaseSector z s else 0) =
      cubeExpectation z (if ∀ j : Fin 3, j ≠ i → s j = 0 then sectorProjection s else 0) := by
    split <;> simp [phaseSector, cubeExpectation]
  unfold pair
  simp_rw [he, ← cubeExpectation_sum]
  congr 1
  rw [sectorSum]
  ext x y
  fin_cases i <;>
    simp [Fin.sum_univ_two, Fin.forall_fin_succ, sectorProjection, pairProjection,
      localProjection, Matrix.kroneckerMap_apply] <;> ring

private noncomputable def actOne (M : FourMatrix) (z : ComplexCube) : ComplexCube :=
  fun i j k => ∑ x, M i x * z x j k
private noncomputable def actTwo (M : FourMatrix) (z : ComplexCube) : ComplexCube :=
  fun i j k => ∑ x, M j x * z i x k
private noncomputable def actThree (M : FourMatrix) (z : ComplexCube) : ComplexCube :=
  fun i j k => ∑ x, M k x * z i j x

private theorem tensorAction (z : ComplexCube) (A B C : FourMatrix) (x : Index) :
    ((A ⊗ₖ (B ⊗ₖ C)) *ᵥ flatten z) x =
      actOne A (actTwo B (actThree C z)) x.1 x.2.1 x.2.2 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    flatten, actOne, actTwo, actThree, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

private theorem tensorExpectation (z : ComplexCube) (A B C : FourMatrix) :
    cubeExpectation z (A ⊗ₖ (B ⊗ₖ C)) =
      momentPair z (actOne A (actTwo B (actThree C z))) / 64 := by
  simp only [cubeExpectation, dotProduct, tensorAction, Pi.star_apply, Fintype.sum_prod_type,
    flatten, momentPair]

private theorem actOne_id (z : ComplexCube) : actOne 1 z = z := by
  funext i j k
  simp [actOne, Matrix.one_apply, ite_mul]

private theorem actTwo_id (z : ComplexCube) : actTwo 1 z = z := by
  funext i j k
  simp [actTwo, Matrix.one_apply, ite_mul]

private theorem actThree_id (z : ComplexCube) : actThree 1 z = z := by
  funext i j k
  simp [actThree, Matrix.one_apply, ite_mul]

private theorem expectation_add (z : ComplexCube) (A B : CubeMatrix) :
    cubeExpectation z (A+B) = cubeExpectation z A + cubeExpectation z B := by
  simp only [cubeExpectation, Matrix.add_mulVec, dotProduct_add, Complex.add_re, add_div]

private theorem expectation_smul (z : ComplexCube) (r : ℝ) (A : CubeMatrix) :
    cubeExpectation z (r • A) = r * cubeExpectation z A := by
  simp only [cubeExpectation, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc]

private theorem rotate_sums {R : Type*} [AddCommMonoid R] (f : Fin 4 → Fin 4 → Fin 4 → R) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

private theorem swap_inner_sums {R : Type*} [AddCommMonoid R] (f : Fin 4 → Fin 4 → Fin 4 → R) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ i, ∑ k, ∑ j, f i j k := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

private theorem marginalSlices (z : ComplexCube) :
    contrast (phaseSector z) 0 = (∑ j, ∑ k, tetraSliceScore (fun i => z i j k))/16 ∧
    contrast (phaseSector z) 1 = (∑ i, ∑ k, tetraSliceScore (fun j => z i j k))/16 ∧
    contrast (phaseSector z) 2 = (∑ i, ∑ j, tetraSliceScore (z i j))/16 := by
  simp_rw [phaseSector_contrast]
  change cubeExpectation z (tetraP ⊗ₖ ((1 : FourMatrix) ⊗ₖ (1 : FourMatrix))) = _ ∧
    cubeExpectation z ((1 : FourMatrix) ⊗ₖ (tetraP ⊗ₖ (1 : FourMatrix))) = _ ∧
    cubeExpectation z ((1 : FourMatrix) ⊗ₖ ((1 : FourMatrix) ⊗ₖ tetraP)) = _
  simp only [tensorExpectation, actOne_id, actTwo_id, actThree_id]
  simp only [tetraSliceScore_eq_quadratic, momentPair, dotProduct, Matrix.mulVec, Pi.star_apply,
    actOne, actTwo, actThree, Complex.re_sum, ← Finset.sum_div]
  constructor
  · rw [rotate_sums]
    ring
  · constructor
    · rw [swap_inner_sums]
      ring
    · ring

private theorem phaseSector_cap (z : ComplexCube) (hz : ∀ i j k, ‖z i j k‖ = 1) (i : Fin 3) :
    contrast (phaseSector z) i ≤ tetraSliceQ := by
  have hline (l : Fin 4 → ℂ) (hl : ∀ i, ‖l i‖ = 1) : tetraSliceScore l ≤ tetraSliceQ :=
    div_le_div_of_nonneg_right (tetraW_flat_normSq_le l hl) (by norm_num)
  have hsum (f : Fin 4 → Fin 4 → ℝ) (h : ∀ j k, f j k ≤ tetraSliceQ) :
      (∑ j, ∑ k, f j k) / 16 ≤ tetraSliceQ := by
    have hh : (∑ j : Fin 4, ∑ k : Fin 4, f j k) ≤ ∑ j : Fin 4, ∑ k : Fin 4, tetraSliceQ :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => h j k))
    simp at hh
    linarith
  obtain ⟨h₁, h₂, h₃⟩ := marginalSlices z
  fin_cases i
  · change contrast (phaseSector z) 0 ≤ tetraSliceQ
    rw [h₁]
    exact hsum _ (fun j k => hline _ (fun i => hz i j k))
  · change contrast (phaseSector z) 1 ≤ tetraSliceQ
    rw [h₂]
    exact hsum _ (fun i k => hline _ (fun j => hz i j k))
  · change contrast (phaseSector z) 2 ≤ tetraSliceQ
    rw [h₃]
    exact hsum _ (fun i j => hline _ (fun k => hz i j k))

private noncomputable def t : ℝ := Real.sqrt 3 / 3

private theorem tetraP_expansion : tetraP = (1/2 : ℝ) • (1 + t • tetraNumerator) := by
  have hpos : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs : (1 / Real.sqrt (3 : ℝ)) = t := by
    unfold t
    field_simp [hpos.ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ext i j
  simp [tetraP, tetraGram, tetraH, tetraScale, hs, Complex.real_smul]
  ring

private theorem selfMoment (z : ComplexCube) (hz : ∀ i j k, ‖z i j k‖ = 1) :
    momentPair z z = 64 := by
  norm_num [momentPair, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hz]

private theorem moment_expansion (z : ComplexCube) (hz : ∀ i j k, ‖z i j k‖ = 1) :
    let s₁ := momentPair z (axis₁ z)
    let s₂ := momentPair z (axis₂ z)
    let s₃ := momentPair z (axis₃ z)
    let e₂ := momentPair z (axis₁ (axis₂ z)) +
      momentPair z (axis₁ (axis₃ z)) + momentPair z (axis₂ (axis₃ z))
    let e₃ := momentPair z (axis₁ (axis₂ (axis₃ z)))
    contrast (phaseSector z) 0 = (64+t*s₁)/128 ∧
    contrast (phaseSector z) 1 = (64+t*s₂)/128 ∧
    contrast (phaseSector z) 2 = (64+t*s₃)/128 ∧
    pairSum (phaseSector z) = (192+2*t*(s₁+s₂+s₃)+t^2*e₂)/256 ∧
    phaseSector z ppp = (64+t*(s₁+s₂+s₃)+t^2*e₂+t^3*e₃)/512 := by
  dsimp only
  simp_rw [phaseSector_contrast]
  unfold pairSum
  rw [Fin.sum_univ_three]
  simp_rw [phaseSector_pair]
  have hp : phaseSector z ppp = cubeExpectation z (tetraP ⊗ₖ (tetraP ⊗ₖ tetraP)) := by
    simp [phaseSector, sectorProjection, localProjection, ppp]
  rw [hp]
  change cubeExpectation z (tetraP ⊗ₖ ((1 : FourMatrix) ⊗ₖ (1 : FourMatrix))) = _ ∧
    cubeExpectation z ((1 : FourMatrix) ⊗ₖ (tetraP ⊗ₖ (1 : FourMatrix))) = _ ∧
    cubeExpectation z ((1 : FourMatrix) ⊗ₖ ((1 : FourMatrix) ⊗ₖ tetraP)) = _ ∧
    cubeExpectation z ((1 : FourMatrix) ⊗ₖ (tetraP ⊗ₖ tetraP)) +
      cubeExpectation z (tetraP ⊗ₖ ((1 : FourMatrix) ⊗ₖ tetraP)) +
      cubeExpectation z (tetraP ⊗ₖ (tetraP ⊗ₖ (1 : FourMatrix))) = _ ∧ _
  simp only [tetraP_expansion, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.add_kronecker, Matrix.kronecker_add, expectation_add, expectation_smul,
    tensorExpectation, actOne_id, actTwo_id, actThree_id, selfMoment z hz]
  simp only [show actOne tetraNumerator = axis₁ from rfl,
    show actTwo tetraNumerator = axis₂ from rfl,
    show actThree tetraNumerator = axis₃ from rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- A physical flat phase table saturating the three marginal witnesses lies in
the checked moment half-space. The assumptions are measured marginal equalities. -/
theorem saturated_phaseSector_separator (z : ComplexCube) (hz : ∀ i j k, ‖z i j k‖ = 1)
    (hsat : ∀ i, contrast (phaseSector z) i = tetraSliceQ) :
    0 ≤ saturatedMoment (Real.sqrt 3) (pairSum (phaseSector z)) (phaseSector z ppp) := by
  obtain ⟨h₁,h₂,h₃⟩ := marginalSlices z
  obtain ⟨l₁,l₂,l₃,_⟩ := saturated_tetra_phase_table z hz
    (h₁.symm.trans (hsat 0)) (h₂.symm.trans (hsat 1)) (h₃.symm.trans (hsat 2))
  have hgood : ComplexCubeGood z :=
    ⟨fun j k => tetra_phase_line_base_zero _ (l₁ j k),
     fun i k => tetra_phase_line_base_zero _ (l₂ i k),
     fun i j => tetra_phase_line_base_zero _ (l₃ i j)⟩
  have hint := saturated_complex_moment_inequality z (hz 0 0 0) hgood
  obtain ⟨e₁,e₂,e₃,hpair,htriple⟩ := moment_expansion z hz
  have hsingle (m : ℝ) (h : (64+t*m)/128 = tetraSliceQ) : m = 96 := by
    have ht : t ≠ 0 := by unfold t; positivity
    have hzero : t*(m-96) = 0 := by unfold tetraSliceQ t at *; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left ht)
  have he₁ := hsingle _ (e₁.symm.trans (hsat 0))
  have he₂ := hsingle _ (e₂.symm.trans (hsat 1))
  have he₃ := hsingle _ (e₃.symm.trans (hsat 2))
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have ht2 : t^2 = 1/3 := by unfold t; nlinarith only [hr]
  have ht3 : t^3 = Real.sqrt 3/9 := by
    rw [pow_succ, ht2]
    unfold t
    ring
  rw [hpair, htriple, he₁, he₂, he₃, ht2, ht3]
  unfold t
  have h := saturatedMoment_energy (Real.sqrt 3)
    (momentPair z (axis₁ (axis₂ z)) + momentPair z (axis₁ (axis₃ z)) +
      momentPair z (axis₂ (axis₃ z))) (momentPair z (axis₁ (axis₂ (axis₃ z)))) hr
  have hp : 0 ≤ Real.sqrt 3 *
      (3 * momentPair z (axis₁ (axis₂ (axis₃ z))) + 216 -
        2 * (momentPair z (axis₁ (axis₂ z)) + momentPair z (axis₁ (axis₃ z)) +
          momentPair z (axis₂ (axis₃ z)))) / 13824 :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hint])) (by norm_num)
  rw [← h] at hp
  convert hp using 1
  congr 1 <;> ring

private def localWeight (a : ℝ) (b : Fin 2) : ℝ := if b = 0 then a else 1-a

/-- The three-use product target has independent sector probability a at each site. -/
def targetSector (a : ℝ) (s : Sector) : ℝ :=
  localWeight a (s 0) * localWeight a (s 1) * localWeight a (s 2)

private theorem targetSector_total (a : ℝ) : ∑ s, targetSector a s = 1 := by
  rw [sectorSum]
  simp [targetSector, localWeight, Fin.sum_univ_two]
  ring

private theorem targetSector_contrast (a : ℝ) (i : Fin 3) : contrast (targetSector a) i = a := by
  unfold contrast
  rw [sectorSum]
  fin_cases i <;> simp [targetSector, localWeight, Fin.sum_univ_two] <;> ring

private theorem targetSector_pair (a : ℝ) (i : Fin 3) : pair (targetSector a) i = a^2 := by
  classical
  unfold pair
  rw [sectorSum]
  fin_cases i <;> simp [targetSector, localWeight, Fin.sum_univ_two, Fin.forall_fin_succ] <;> ring

private theorem targetSector_triple (a : ℝ) : targetSector a ppp = a^3 := by
  simp [targetSector, localWeight, ppp, pow_succ]

noncomputable def mixedPhaseSector {R : Type*} [Fintype R]
    (w : R → ℝ) (z : R → ComplexCube) (s : Sector) : ℝ :=
  ∑ r, w r * phaseSector (z r) s

private theorem filterMixed {R : Type*} [Fintype R] (condition : Sector → Prop)
    [DecidablePred condition] (w : R → ℝ) (z : R → ComplexCube) :
    (∑ s, if condition s then mixedPhaseSector w z s else 0) =
      ∑ r, w r * ∑ s, if condition s then phaseSector (z r) s else 0 := by
  have h (s : Sector) : (if condition s then mixedPhaseSector w z s else 0) =
      ∑ r, w r * (if condition s then phaseSector (z r) s else 0) := by
    split <;> simp [mixedPhaseSector]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- Every finite mixture of physical flat phase tables is strictly separated
from the independent target law throughout the positive-defect interval. -/
theorem mixedPhaseSector_l1_strict {R : Type*} [Fintype R]
    (w : R → ℝ) (z : R → ComplexCube) (hw : ∀ r, 0 ≤ w r) (htot : ∑ r, w r = 1)
    (hz : ∀ r i j k, ‖z r i j k‖ = 1)
    (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1) :
    2*(a-tetraSliceQ) < ∑ s, |targetSector a s - mixedPhaseSector w z s| := by
  have hsum : ∑ s, mixedPhaseSector w z s = 1 := by
    unfold mixedPhaseSector
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, phaseSector_total _ (hz _), mul_one]
    exact htot
  have hcontrast (i : Fin 3) : contrast (mixedPhaseSector w z) i =
      ∑ r, w r * contrast (phaseSector (z r)) i := filterMixed (fun s => s i = 0) w z
  have hpair (i : Fin 3) : pair (mixedPhaseSector w z) i =
      ∑ r, w r * pair (phaseSector (z r)) i := by
    classical
    exact filterMixed (fun s => ∀ j : Fin 3, j ≠ i → s j = 0) w z
  have hpairs : pairSum (mixedPhaseSector w z) =
      ∑ r, w r * pairSum (phaseSector (z r)) := by
    unfold pairSum
    simp_rw [hpair]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  apply sector_l1_strict _ _ a ha ha1
    ((targetSector_total a).trans hsum.symm) (targetSector_contrast a)
    (targetSector_pair a) (targetSector_triple a)
  · intro i
    rw [hcontrast]
    have h := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (phaseSector_cap _ (hz r) i) (hw r))
    simpa only [← Finset.sum_mul, htot, one_mul] using h
  · intro hs
    rw [hpairs]
    exact separator_of_convex_average w (fun r => pairSum (phaseSector (z r)))
      (fun r => phaseSector (z r) ppp) (fun r => contrast (phaseSector (z r)))
      (Real.sqrt 3) hw htot (fun r => phaseSector_cap _ (hz r))
      (fun i => (hcontrast i).symm.trans (hs i))
      (fun r => saturated_phaseSector_separator _ (hz r))

#print axioms mixedPhaseSector_l1_strict

end FixedMarginal.SaturatedChannelBridge
