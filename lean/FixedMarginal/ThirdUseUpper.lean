import FixedMarginal.CollectiveUpper
import FixedMarginal.LocalTetraTwirl
import FixedMarginal.ThirdUsePhase

/-! Upper certificates on the finite-ancilla nuclear-norm unit ball. -/

namespace FixedMarginal

open Matrix TraceDual CollectiveUpper
open scoped Matrix Kronecker BigOperators ComplexOrder

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private theorem thirdUpper_nuclear_neg_le (X : Matrix n n ℂ) :
    nuclearNorm (-X) ≤ nuclearNorm X := by
  apply nuclearNorm_le
  intro Y hY
  have hn : IsContraction (-Y) := by simpa [IsContraction] using hY
  rw [show tracePair Y (-X) = tracePair (-Y) X by simp [tracePair]]
  exact tracePair_le_nuclearNorm hn

/-- If a correlation competitor contains a positive residual after removing
weight (w) on the target symbol, its unrestricted finite-ancilla error is
at most (2(1-w)). No Hermiticity or positivity of the input operator is assumed. -/
theorem schur_common_component_upper
    (H C : Matrix n n ℂ) (hH : H.PosSemidef) (hHd : ∀ i, H i i = 1)
    (hCd : ∀ i, C i i = 1) (w : ℝ) (hw : w < 1)
    (hres : (C - w • H).PosSemidef)
    (X : Matrix (n × m) (n × m) ℂ) (hX : nuclearNorm X ≤ 1) :
    nuclearNorm (schurWithAncilla H X - schurWithAncilla C X) ≤ 2*(1-w) := by
  let R := (1-w)⁻¹ • (C - w • H)
  have hpos : 0 < 1-w := sub_pos.mpr hw
  have hR : R.PosSemidef := hres.smul (inv_nonneg.mpr hpos.le)
  have hRd (i : n) : R i i = 1 := by
    simp only [R, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, hCd, hHd,
      mul_one, Complex.ofReal_inv]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hpos.ne']
  have hid : C = w • H + (1-w) • R := by
    dsimp only [R]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
  have hdiff : schurWithAncilla H X - schurWithAncilla C X =
      (1-w) • (schurWithAncilla H X - schurWithAncilla R X) := by
    rw [hid]
    ext i j
    simp [schurWithAncilla, Complex.real_smul, Complex.ofReal_sub]
    ring
  rw [hdiff, nuclearNorm_real_smul _ hpos.le]
  have hA := (schurWithAncilla_nuclearNorm_contraction H hH hHd X).trans hX
  have hB := (schurWithAncilla_nuclearNorm_contraction R hR hRd X).trans hX
  have hab : nuclearNorm (schurWithAncilla H X - schurWithAncilla R X) ≤ 2 := by
    rw [sub_eq_add_neg]
    have h := (nuclearNorm_add_le _ _).trans
      (add_le_add hA ((thirdUpper_nuclear_neg_le _).trans hB))
    linarith
  rw [mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hab hpos.le

/-- The complement compression gives a positive residual whenever a
positive competitor has the specified common scalar block. -/
theorem schur_projection_residual_posSemidef
    (P H C : Matrix n n ℂ) (hP : Pᴴ = P) (hPH : P*H = H)
    (hC : C.PosSemidef) (w : ℝ) (hleft : P*C = w • H) (hright : C*P = w • H) :
    (C - w • H).PosSemidef := by
  have heq : (1-P) * C * (1-P) = C - w • H := by
    calc
      _ = C - P*C - C*P + P*(C*P) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc]
        abel
      _ = _ := by rw [hleft, hright, Matrix.mul_smul, hPH]; abel
  have hp : (1-P)ᴴ = 1-P := by simp [hP]
  have h := hC.conjTranspose_mul_mul_same (1-P)
  rw [hp, heq] at h
  exact h

abbrev ThirdUseUpperIndex := Fin 4 × Fin 4 × Fin 4
abbrev ThirdUseOrbitIndex := Fin 12 × Fin 12 × Fin 12

variable (P : Matrix (Fin 4) (Fin 4) ℂ)

private noncomputable def tripleProjection : Matrix ThirdUseUpperIndex ThirdUseUpperIndex ℂ :=
  P ⊗ₖ (P ⊗ₖ P)

private noncomputable def siteKernel (u v : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((P v u / 2) : ℂ) • P + (((1-P) v u / 2) : ℂ) • (1-P)

private noncomputable def tensorKernel (u v : ThirdUseUpperIndex) :
    Matrix ThirdUseUpperIndex ThirdUseUpperIndex ℂ :=
  siteKernel P u.1 v.1 ⊗ₖ (siteKernel P u.2.1 v.2.1 ⊗ₖ siteKernel P u.2.2 v.2.2)

private noncomputable def orbitKernel (z : ThirdUseUpperIndex → ℂ) :
    Matrix ThirdUseUpperIndex ThirdUseUpperIndex ℂ :=
  ∑ u, ∑ v, (z u * star (z v)) • tensorKernel P u v

private theorem siteKernel_left (hP : P*P = P) (u v : Fin 4) :
    P * siteKernel P u v = (P v u / 2) • P := by
  simp [siteKernel, Matrix.mul_add, Matrix.mul_sub, hP]

private theorem tensorKernel_left (hP : P*P = P) (u v : ThirdUseUpperIndex) :
    tripleProjection P * tensorKernel P u v =
      ((tripleProjection P) v u / 8) • tripleProjection P := by
  unfold tripleProjection tensorKernel
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [siteKernel_left P hP]
  ext x y
  simp [Matrix.kroneckerMap_apply]
  ring

private theorem orbitKernel_left (hP : P*P = P) (z : ThirdUseUpperIndex → ℂ) :
    tripleProjection P * orbitKernel P z =
      ((star z ⬝ᵥ (tripleProjection P) *ᵥ z) / 8) • tripleProjection P := by
  unfold orbitKernel
  simp only [Matrix.mul_sum, Matrix.mul_smul, tensorKernel_left P hP]
  simp_rw [smul_smul]
  simp_rw [← Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

private noncomputable def tensorMonomial (U : Fin 12 → Matrix (Fin 4) (Fin 4) ℂ)
    (r : ThirdUseOrbitIndex) : Matrix ThirdUseUpperIndex ThirdUseUpperIndex ℂ :=
  U r.1 ⊗ₖ (U r.2.1 ⊗ₖ U r.2.2)

private theorem tensorMonomial_vector
    (U : Fin 12 → Matrix (Fin 4) (Fin 4) ℂ)
    (perm : Fin 12 → Fin 4 → Fin 4) (phase : Fin 12 → Fin 4 → ℂ)
    (hU : ∀ r i j, U r i j = phase r i * (1 : Matrix (Fin 4) (Fin 4) ℂ) (perm r i) j)
    (z : ThirdUseUpperIndex → ℂ) (r : ThirdUseOrbitIndex) (x : ThirdUseUpperIndex) :
    (tensorMonomial U r *ᵥ z) x =
      (phase r.1 x.1 * (phase r.2.1 x.2.1 * phase r.2.2 x.2.2)) *
        z (perm r.1 x.1, perm r.2.1 x.2.1, perm r.2.2 x.2.2) := by
  simp only [Matrix.mulVec, dotProduct, tensorMonomial, Matrix.kroneckerMap_apply, hU,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, zero_mul,
    ite_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private noncomputable def tripleOrbit
    (U : Fin 12 → Matrix (Fin 4) (Fin 4) ℂ)
    (perm : Fin 12 → Fin 4 → Fin 4) (phase : Fin 12 → Fin 4 → ℂ)
    (hU : ∀ r i j, U r i j = phase r i * (1 : Matrix (Fin 4) (Fin 4) ℂ) (perm r i) j)
    (hphase : ∀ r i, ‖phase r i‖ = 1)
    (z : ThirdUseUpperIndex → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    PhaseMixture ThirdUseUpperIndex ThirdUseOrbitIndex where
  weight _ := 1/1728
  phase r := tensorMonomial U r *ᵥ z
  nonnegative _ := by norm_num
  total := by norm_num [Fintype.card_prod]
  unit r i := by rw [tensorMonomial_vector U perm phase hU]; simp [hphase, hz]

set_option maxRecDepth 2048 in
private theorem orbit_symbol
    (U : Fin 12 → Matrix (Fin 4) (Fin 4) ℂ)
    (perm : Fin 12 → Fin 4 → Fin 4) (phase : Fin 12 → Fin 4 → ℂ)
    (hU : ∀ r i j, U r i j = phase r i * (1 : Matrix (Fin 4) (Fin 4) ℂ) (perm r i) j)
    (hphase : ∀ r i, ‖phase r i‖ = 1)
    (hkernel : ∀ i j k l : Fin 4, (1/12 : ℂ) *
      (∑ r, U r i k * star (U r j l)) = siteKernel P k l i j)
    (z : ThirdUseUpperIndex → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (tripleOrbit U perm phase hU hphase z hz).symbol = orbitKernel P z := by
  ext x y
  simp only [PhaseMixture.symbol, tripleOrbit, orbitKernel, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  calc
    _ = (z u * star (z v)) * ∑ r : ThirdUseOrbitIndex, (1/1728 : ℂ) *
        (tensorMonomial U r x u * star (tensorMonomial U r y v)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by
      congr 1
      let f (r : Fin 12) := U r x.1 u.1 * star (U r y.1 v.1)
      let g (r : Fin 12) := U r x.2.1 u.2.1 * star (U r y.2.1 v.2.1)
      let h (r : Fin 12) := U r x.2.2 u.2.2 * star (U r y.2.2 v.2.2)
      have hfact : (∑ r : ThirdUseOrbitIndex, f r.1 * (g r.2.1 * h r.2.2)) =
          (∑ r, f r) * ((∑ r, g r) * ∑ r, h r) := by
        simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
      calc
        _ = (1/1728 : ℂ) * ∑ r : ThirdUseOrbitIndex, f r.1 * (g r.2.1 * h r.2.2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          simp only [tensorMonomial, Matrix.kroneckerMap_apply, star_mul', f, g, h]
          ring
        _ = _ := by
          rw [hfact]
          simp only [tensorKernel, Matrix.kroneckerMap_apply, ← hkernel]
          change (1/1728 : ℂ) * ((∑ r, f r) * ((∑ r, g r) * ∑ r, h r)) =
            ((1/12 : ℂ) * ∑ r, f r) * (((1/12 : ℂ) * ∑ r, g r) * ((1/12 : ℂ) * ∑ r, h r))
          ring

private theorem phaseMixture_positive {ι : Type*} [Fintype ι]
    (C : PhaseMixture ThirdUseUpperIndex ι) : C.symbol.PosSemidef := by
  classical
  have hs : C.symbol = ∑ r, C.weight r • vecMulVec (C.phase r) (star (C.phase r)) := by
    ext i j
    simp [PhaseMixture.symbol, Matrix.sum_apply, Matrix.vecMulVec_apply, Complex.real_smul]
  rw [hs]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert r s hr ih =>
    rw [Finset.sum_insert hr]
    exact ((Matrix.posSemidef_vecMulVec_self_star _).smul (C.nonnegative r)).add ih

private theorem phaseMixture_diagonal {ι : Type*} [Fintype ι]
    (C : PhaseMixture ThirdUseUpperIndex ι) (i : ThirdUseUpperIndex) : C.symbol i i = 1 := by
  simp only [PhaseMixture.symbol, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, C.unit, one_pow, Complex.ofReal_one, mul_one,
    ← Complex.ofReal_sum, C.total]

/-- The independent 12³-term local orbit of a unimodular phase table. -/
noncomputable def thirdUsePhaseUpperMixture
    (z : ThirdUseUpperIndex → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    PhaseMixture ThirdUseUpperIndex ThirdUseOrbitIndex :=
  tripleOrbit tetraTwirlMonomial tetraTwirlPerm tetraTwirlPhase (fun _ _ _ => rfl)
    tetraTwirlPhase_unit z hz

private theorem upper_symbol_kernel (z : ThirdUseUpperIndex → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (thirdUsePhaseUpperMixture z hz).symbol = orbitKernel tetraP z := by
  apply orbit_symbol
  intro i j k l
  rw [tetraTwirl_kernel]
  simp [siteKernel]
  ring

/-- Convert a normalized matrix-entry overlap certificate to the Gram quadratic. -/
theorem thirdUsePhase_energy_of_normalized_overlap (z : ThirdUseUpperIndex → ℂ) (w : ℂ)
    (h : (1 / 64 : ℂ) * (∑ x, ∑ y,
      (star (z x) * z y) * (tetraP ⊗ₖ (tetraP ⊗ₖ tetraP)) x y) = w) :
    (star z ⬝ᵥ (tetraP ⊗ₖ (tetraP ⊗ₖ tetraP)) *ᵥ z) = 64*w := by
  have hh : (star z ⬝ᵥ (tripleProjection tetraP) *ᵥ z) =
      ∑ x : ThirdUseUpperIndex, ∑ y : ThirdUseUpperIndex,
        (star (z x) * z y) * (tripleProjection tetraP) x y := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  change (star z ⬝ᵥ (tripleProjection tetraP) *ᵥ z) = _
  rw [hh]
  change (1 / 64 : ℂ) * (∑ x : ThirdUseUpperIndex, ∑ y : ThirdUseUpperIndex,
    (star (z x) * z y) * (tripleProjection tetraP) x y) = _ at h
  linear_combination 64*h

/-- Every certified phase-table overlap gives a constructive upper bound on the
entire finite-ancilla nuclear unit ball for three noiseless tetrahedral channels. -/
theorem thirdUse_phase_diamond_upper (z : ThirdUseUpperIndex → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (w : ℝ) (hw : w < 1)
    (hEnergy : (star z ⬝ᵥ (tetraP ⊗ₖ (tetraP ⊗ₖ tetraP)) *ᵥ z) = (64 : ℂ)*(w : ℂ))
    (X : Matrix (ThirdUseUpperIndex × m) (ThirdUseUpperIndex × m) ℂ) (hX : nuclearNorm X ≤ 1) :
    nuclearNorm (schurWithAncilla (tetraGram ⊗ₖ (tetraGram ⊗ₖ tetraGram)) X -
      schurWithAncilla (thirdUsePhaseUpperMixture z hz).symbol X) ≤ 2*(1-w) := by
  let R := tripleProjection tetraP
  let H := (8 : ℂ) • R
  let C := (thirdUsePhaseUpperMixture z hz).symbol
  have hR : Rᴴ = R := by
    simp only [R, tripleProjection, Matrix.conjTranspose_kronecker, tetraP_herm]
  have hRR : R*R = R := by
    simp only [R, tripleProjection, ← Matrix.mul_kronecker_mul, tetraP_sq]
  have hH : H.PosSemidef := by
    have hp : R.PosSemidef := by
      simpa only [hR, hRR] using Matrix.posSemidef_self_mul_conjTranspose R
    change ((8 : ℝ) • R).PosSemidef
    exact hp.smul (by norm_num)
  have hHd (i : ThirdUseUpperIndex) : H i i = 1 := by
    simp only [H, R, tripleProjection, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, tetraP_diag]
    norm_num
  have hLeft : R*C = w • H := by
    rw [show C = orbitKernel tetraP z from upper_symbol_kernel z hz]
    change tripleProjection tetraP * orbitKernel tetraP z = _
    change (star z ⬝ᵥ (tripleProjection tetraP) *ᵥ z) = (64 : ℂ)*(w : ℂ) at hEnergy
    rw [orbitKernel_left tetraP tetraP_sq, hEnergy]
    ext i j
    simp only [H, R, Complex.real_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  have hRight : C*R = w • H := by
    have hh : Hᴴ = H := by
      simp [H, Matrix.conjTranspose_smul, hR]
    have hc : Cᴴ = C := (phaseMixture_positive (thirdUsePhaseUpperMixture z hz)).isHermitian.eq
    have h := congrArg Matrix.conjTranspose hLeft
    simpa only [Matrix.conjTranspose_mul, hR, hc, Matrix.conjTranspose_smul,
      star_trivial, hh] using h
  have hPH : R*H = H := by simp [H, hRR]
  have hres := schur_projection_residual_posSemidef R H C hR hPH
    (phaseMixture_positive (thirdUsePhaseUpperMixture z hz)) w hLeft hRight
  have hu := schur_common_component_upper H C hH hHd
    (phaseMixture_diagonal (thirdUsePhaseUpperMixture z hz)) w hw hres X hX
  have hsymbol : tetraGram ⊗ₖ (tetraGram ⊗ₖ tetraGram) = H := by
    rw [tetraGram_eq_two_smul_tetraP]
    ext i j
    simp only [H, R, tripleProjection, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsymbol]
  exact hu

/-- The 12³-term independent local orbit of the fourth-root GHZ phase table. -/
noncomputable def thirdUseUpperMixture : PhaseMixture ThirdUseUpperIndex ThirdUseOrbitIndex :=
  thirdUsePhaseUpperMixture thirdUsePhase thirdUsePhase_unit

/-- The exact finite-ancilla upper bound furnished by the fourth-root table. -/
theorem thirdUse_diamond_upper
    (X : Matrix (ThirdUseUpperIndex × m) (ThirdUseUpperIndex × m) ℂ) (hX : nuclearNorm X ≤ 1) :
    nuclearNorm (schurWithAncilla (tetraGram ⊗ₖ (tetraGram ⊗ₖ tetraGram)) X -
      schurWithAncilla thirdUseUpperMixture.symbol X) ≤ 67/64 - Real.sqrt 3/2 := by
  let w : ℝ := (61 + 32*Real.sqrt 3)/128
  have hw : w < 1 := by
    have h : Real.sqrt 3 < (2 : ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
    dsimp [w]
    linarith
  have he : (star thirdUsePhase ⬝ᵥ (tetraP ⊗ₖ (tetraP ⊗ₖ tetraP)) *ᵥ thirdUsePhase) =
      (64 : ℂ)*(w : ℂ) := by
    apply thirdUsePhase_energy_of_normalized_overlap
    simpa only [w, rootThree, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat] using thirdUsePhase_kron_overlap
  exact (thirdUse_phase_diamond_upper thirdUsePhase thirdUsePhase_unit w hw he X hX).trans
    (by dsimp [w]; linarith)

#print axioms thirdUse_phase_diamond_upper
#print axioms thirdUse_diamond_upper
#print axioms schur_common_component_upper
#print axioms schur_projection_residual_posSemidef

end FixedMarginal
