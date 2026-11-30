/-
Parts of the phase averaging proof are adapted from the trureturing project,
commit 9b8a8715d523932eea2429bb953c4ac8201bec93,
D5/S3/QuantumChannels/SchurChannelMixedUnitaryDistance.lean, lines 595–704.
Licensed under Apache-2.0. See LICENSE-Apache-2.0.txt.
Adaptation uses the FixedMarginal matrix and sector definitions.
-/
import FixedMarginal.SaturatedChannelBridge
import FixedMarginal.Polydisc

open Matrix
open scoped BigOperators Matrix Kronecker

namespace FixedMarginal.PhaseMixtureRecovery

open SaturatedChannelBridge SaturatedCube SaturatedEquality

private theorem disk_midpoint_phases (a : ℂ) (ha : ‖a‖ ≤ 1) :
    ∃ z : Bool → ℂ, (∀ b, star (z b) * z b = 1) ∧
      (z false + z true) / 2 = a := by
  by_cases haz : a = 0
  · subst a
    refine ⟨fun b => if b then -1 else 1, ?_, ?_⟩
    · intro b; cases b <;> norm_num
    · norm_num
  let r : ℝ := ‖a‖
  have hr : 0 < r := norm_pos_iff.mpr haz
  let q : ℂ := a / (r : ℂ)
  have hq : star q * q = 1 := by
    dsimp [q, r]
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.conj_mul']
    simp [pow_two, haz]
  have hqr : q * (r : ℂ) = a := by
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')
  let s : ℝ := Real.sqrt (1-r^2)
  let t : Bool → ℂ := fun b => (r : ℂ) + (if b then 1 else -1) * Complex.I * (s : ℂ)
  refine ⟨fun b => q * t b, ?_, ?_⟩
  · intro b
    have ht : star (t b) * t b = 1 := by
      have hr1 : ‖r‖ ≤ 1 := by simpa [r] using ha
      cases b
      · simpa [t, s, Complex.normSq_eq_conj_mul_self, sub_eq_add_neg] using
          congrArg (fun x : ℝ => (x : ℂ))
            (Complex.normSq_ofReal_sub_I_mul_sqrt_one_sub hr1)
      · simpa [t, s, Complex.normSq_eq_conj_mul_self] using
          congrArg (fun x : ℝ => (x : ℂ))
            (Complex.normSq_ofReal_add_I_mul_sqrt_one_sub hr1)
    calc
      star (q * t b) * (q * t b) = (star q * q) * (star (t b) * t b) := by
        simp only [StarMul.star_mul]; ring
      _ = 1 := by rw [hq, ht]; norm_num
  · dsimp [t]
    norm_num
    calc
      (q * ((r : ℂ) + -(Complex.I * (s : ℂ))) +
        q * ((r : ℂ) + Complex.I * (s : ℂ))) / 2 = q * (r : ℂ) := by ring
      _ = a := hqr

private theorem uniform_coordinate_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (f : Bool → ℂ) :
    (∑ ε : ι → Bool, f (ε i)) =
      (Fintype.card ({j : ι // j ≠ i} → Bool) : ℂ) * (f false + f true) := by
  let e := Equiv.piSplitAt i (fun _ : ι => Bool)
  rw [← e.symm.sum_comp (fun ε : ι → Bool => f (ε i))]
  simp [e, Equiv.piSplitAt, Fintype.sum_prod_type, add_mul, mul_comm]
  ring

private theorem uniform_two_coordinate_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (i j : ι) (hij : i ≠ j) (f g : Bool → ℂ) :
    (∑ ε : ι → Bool, f (ε i) * g (ε j)) =
      (Fintype.card ({k : {k : ι // k ≠ i} // k ≠ ⟨j, Ne.symm hij⟩} → Bool) : ℂ) *
      (f false + f true) * (g false + g true) := by
  let e := Equiv.piSplitAt i (fun _ : ι => Bool)
  rw [← e.symm.sum_comp (fun ε : ι → Bool => f (ε i) * g (ε j))]
  rw [Fintype.sum_prod_type]
  have h1 (b : Bool) (ε : {j : ι // j ≠ i} → Bool) : e.symm (b, ε) i = b := by
    simp [e, Equiv.piSplitAt]
  have h2 (b : Bool) (ε : {j : ι // j ≠ i} → Bool) :
      e.symm (b, ε) j = ε ⟨j, Ne.symm hij⟩ := by
    simp [e, Equiv.piSplitAt, Ne.symm hij]
  simp_rw [h1, h2, ← Finset.mul_sum, uniform_coordinate_sum (ι := {k : ι // k ≠ i}) ⟨j, Ne.symm hij⟩ g]
  simp [mul_add, add_mul]
  ring

private theorem bool_function_card_split {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    Fintype.card (ι → Bool) = 2 * Fintype.card ({j : ι // j ≠ i} → Bool) := by
  simpa using Fintype.card_congr (Equiv.piSplitAt i (fun _ : ι => Bool))

private theorem uniform_two_coordinate_average {ι : Type} [Fintype ι] [DecidableEq ι]
    (i j : ι) (hij : i ≠ j) (f g : Bool → ℂ) :
    (Fintype.card (ι → Bool) : ℂ)⁻¹ *
      (∑ ε : ι → Bool, f (ε i) * g (ε j)) =
      ((f false + f true) / 2) * ((g false + g true) / 2) := by
  let m : ℕ := Fintype.card
    ({k : {k : ι // k ≠ i} // k ≠ ⟨j, Ne.symm hij⟩} → Bool)
  have hm : (m : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : m ≠ 0)
  have hc : Fintype.card (ι → Bool) = 4 * m := by
    rw [bool_function_card_split i,
      bool_function_card_split (ι := {k : ι // k ≠ i}) ⟨j, Ne.symm hij⟩]
    dsimp [m]; ring
  rw [uniform_two_coordinate_sum i j hij f g, hc]
  change ((4 * m : ℕ) : ℂ)⁻¹ * ((m : ℂ) * (f false + f true) * (g false + g true)) = _
  push_cast
  field_simp
  ring

private theorem phase_kernel_average {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (z : ι → Bool → ℂ)
    (hz : ∀ i b, star (z i b) * z i b = 1)
    (hm : ∀ i, (z i false + z i true) / 2 = a i) (i j : ι) :
    (Fintype.card (ι → Bool) : ℂ)⁻¹ *
      (∑ ε : ι → Bool, z i (ε i) * star (z j (ε j))) =
      if i = j then 1 else a i * star (a j) := by
  by_cases hij : i = j
  · subst j
    have hf : ∀ ε : ι → Bool, z i (ε i) * star (z i (ε i)) = 1 := by
      intro ε; simpa [mul_comm] using hz i (ε i)
    simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card (ι → Bool) ≠ 0))
  · rw [if_neg hij, uniform_two_coordinate_average i j hij (z i) (fun b => star (z j b))]
    rw [hm i]
    have hh : (star (z j false) + star (z j true)) / 2 = star (a j) := by
      have hh := congrArg (starRingEnd ℂ) (hm j)
      change star ((z j false + z j true) / (2 : ℂ)) = star (a j) at hh
      simpa only [star_div₀, star_add, star_ofNat] using hh
    rw [hh]

/-- Covariance of independent unit phases with prescribed means `d`. -/
def recoveredKernel {ι : Type} [DecidableEq ι] (d : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => if i = j then 1 else d i * star (d j)

noncomputable def phaseWeight (ι : Type) [Fintype ι] [DecidableEq ι] : ℝ :=
  (Fintype.card (ι → Bool) : ℝ)⁻¹

theorem phaseWeight_nonneg (ι : Type) [Fintype ι] [DecidableEq ι] : 0 ≤ phaseWeight ι := by
  exact inv_nonneg.mpr (Nat.cast_nonneg _)

theorem phaseWeight_total (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ _ : ι → Bool, phaseWeight ι = 1 := by
  simp only [phaseWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card (ι → Bool) ≠ 0))

/-- The same finite phase distribution works for all matrix entries. -/
theorem recoveredKernel_is_phase_mixture {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (hd : ∀ i, ‖d i‖ ≤ 1) :
    ∃ v : (ι → Bool) → ι → ℂ, (∀ ε i, ‖v ε i‖ = 1) ∧
      recoveredKernel d =
        ∑ ε, (phaseWeight ι : ℂ) • vecMulVec (v ε) (star (v ε)) := by
  classical
  choose z hz hm using fun i => disk_midpoint_phases (d i) (hd i)
  let v : (ι → Bool) → ι → ℂ := fun ε i => z i (ε i)
  have hcast : (phaseWeight ι : ℂ) = (Fintype.card (ι → Bool) : ℂ)⁻¹ := by
    simp [phaseWeight]
  refine ⟨v, ?_, ?_⟩
  · intro ε i
    have hs : ‖v ε i‖ ^ 2 = 1 := by
      simpa only [v, RCLike.star_def, Complex.conj_mul', pow_two, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.one_re]
        using congrArg Complex.re (hz i (ε i))
    nlinarith [norm_nonneg (v ε i)]
  · ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, v, ← Finset.mul_sum, hcast, recoveredKernel]
    exact (phase_kernel_average d z hz hm i j).symm

theorem sectorProjection_diag (s : Sector) (i : Index) :
    sectorProjection s i i = (1 / 8 : ℂ) := by
  have h (b : Fin 2) (x : Fin 4) :
      (if b = 0 then tetraP else 1 - tetraP : FourMatrix) x x = (1 / 2 : ℂ) := by
    split
    · exact tetraP_diag x
    · simp only [Matrix.sub_apply, Matrix.one_apply_eq, tetraP_diag]
      norm_num
  change
    (if s 0 = 0 then tetraP else 1 - tetraP : FourMatrix) i.1 i.1 *
      ((if s 1 = 0 then tetraP else 1 - tetraP : FourMatrix) i.2.1 i.2.1 *
        (if s 2 = 0 then tetraP else 1 - tetraP : FourMatrix) i.2.2 i.2.2) = _
  rw [h, h, h]
  norm_num

private noncomputable def sectorMass (C : CubeMatrix) (s : Sector) : ℝ :=
  ((sectorProjection s * C).trace.re) / 64

/-- Sector law of the phase covariance completed with the missing diagonal mass. -/
noncomputable def recoveredSector (d : Index → ℂ) (s : Sector) : ℝ :=
  ((star d ⬝ᵥ sectorProjection s *ᵥ d).re) / 64 +
    (1 - (∑ i, ‖d i‖ ^ 2) / 64) / 8

private theorem sectorMass_outer (d : Index → ℂ) (s : Sector) :
    sectorMass (vecMulVec d (star d)) s =
      ((star d ⬝ᵥ sectorProjection s *ᵥ d).re) / 64 := by
  rw [sectorMass, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

private theorem sectorMass_kernel (d : Index → ℂ) (s : Sector) :
    sectorMass (recoveredKernel d) s = recoveredSector d s := by
  have hsplit : recoveredKernel d =
      vecMulVec d (star d) + diagonal (fun i => 1 - d i * star (d i)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [recoveredKernel, vecMulVec_apply]
    · simp [recoveredKernel, vecMulVec_apply, h]
  have hdiag : (sectorProjection s *
      diagonal (fun i => 1 - d i * star (d i))).trace.re =
        (1 / 8 : ℝ) * (64 - ∑ i, ‖d i‖ ^ 2) := by
    have hpoint (i : Index) :
        ((1 / 8 : ℂ) * (1 - d i * star (d i))).re = (1 / 8 : ℝ) * (1 - ‖d i‖ ^ 2) := by
      have hc : (1 / 8 : ℂ) * (1 - d i * star (d i)) =
          (((1 / 8 : ℝ) * (1 - ‖d i‖ ^ 2)) : ℂ) := by
        simp [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hc]
      simp [pow_two, Complex.mul_re, Complex.sub_re]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, sectorProjection_diag,
      Complex.re_sum, hpoint]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    norm_num [Fintype.card_prod]
  rw [hsplit]
  unfold sectorMass recoveredSector
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, add_div, hdiag]
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  ring

private theorem sectorMass_sum {R : Type*} [Fintype R] (p : R → ℝ) (C : R → CubeMatrix)
    (s : Sector) : sectorMass (∑ r, (p r : ℂ) • C r) s = ∑ r, p r * sectorMass (C r) s := by
  simp only [sectorMass, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_div,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc]

/-- A single flat-phase mixture realizes all eight recovered sector probabilities. -/
theorem recoveredSector_is_phase_mixture (d : Index → ℂ) (hd : ∀ i, ‖d i‖ ≤ 1) :
    ∃ z : (Index → Bool) → ComplexCube, (∀ ε i j k, ‖z ε i j k‖ = 1) ∧
      ∀ s, mixedPhaseSector (fun _ => phaseWeight Index) z s = recoveredSector d s := by
  obtain ⟨v, hv, hkernel⟩ := recoveredKernel_is_phase_mixture d hd
  let z : (Index → Bool) → ComplexCube := fun ε i j k => v ε (i, j, k)
  refine ⟨z, fun ε i j k => hv ε (i, j, k), ?_⟩
  intro s
  rw [← sectorMass_kernel, hkernel, sectorMass_sum]
  unfold mixedPhaseSector
  apply Finset.sum_congr rfl
  intro ε _
  rw [sectorMass_outer]
  rfl

/-- The sector law of an arbitrary finite mixture of polydisc diagonals obeys
the same strict gap as the flat-phase competitors. -/
theorem mixedRecoveredSector_l1_strict {R : Type*} [Fintype R]
    (p : R → ℝ) (d : R → Index → ℂ) (hp : ∀ r, 0 ≤ p r) (htotal : ∑ r, p r = 1)
    (hd : ∀ r i, ‖d r i‖ ≤ 1) (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1) :
    2 * (a - tetraSliceQ) < ∑ s, |targetSector a s - ∑ r, p r * recoveredSector (d r) s| := by
  choose z hz hlaw using fun r => recoveredSector_is_phase_mixture (d r) (hd r)
  let w : R × (Index → Bool) → ℝ := fun x => p x.1 * phaseWeight Index
  let flat : R × (Index → Bool) → ComplexCube := fun x => z x.1 x.2
  have hw (x : R × (Index → Bool)) : 0 ≤ w x :=
    mul_nonneg (hp x.1) (phaseWeight_nonneg Index)
  have hsum : ∑ x, w x = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w, ← Finset.mul_sum, phaseWeight_total, mul_one, htotal]
  have hsector (s : Sector) :
      mixedPhaseSector w flat s = ∑ r, p r * recoveredSector (d r) s := by
    unfold mixedPhaseSector
    rw [Fintype.sum_prod_type]
    simp only [w, flat, mul_assoc, ← Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have h := hlaw r s
    simp only [mixedPhaseSector, ← Finset.mul_sum] at h
    rw [h]
  simpa only [hsector] using
    mixedPhaseSector_l1_strict w flat hw hsum (fun x => hz x.1 x.2) a ha ha1

theorem unitaryRecoveredSector_l1_strict {R : Type*} [Fintype R]
    (p : R → ℝ) (U : R → CubeMatrix) (hp : ∀ r, 0 ≤ p r) (htotal : ∑ r, p r = 1)
    (hU : ∀ r, U r * (U r)ᴴ = 1) (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1) :
    2 * (a - tetraSliceQ) <
      ∑ s, |targetSector a s - ∑ r, p r * recoveredSector (fun i => U r i i) s| :=
  mixedRecoveredSector_l1_strict p _ hp htotal
    (fun r i => unitary_diagonal_norm_le_one (U r) (hU r) i) a ha ha1

#print axioms recoveredKernel_is_phase_mixture
#print axioms recoveredSector_is_phase_mixture
#print axioms unitaryRecoveredSector_l1_strict

end FixedMarginal.PhaseMixtureRecovery
