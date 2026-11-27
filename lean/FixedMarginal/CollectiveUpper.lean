import FixedMarginal.CollectiveWeights
import FixedMarginal.CollectiveOrbit
import FixedMarginal.Threshold
import FixedMarginal.CorrelationContraction

/-! A physical two-use phase competitor and its finite-ancilla upper bound. -/

namespace FixedMarginal.CollectiveUpper

open Matrix TraceDual CollectiveWeights
open scoped BigOperators Matrix Kronecker ComplexOrder

abbrev Base := Fin 4
abbrev TwoUses := Base × Base

/-- A finite mixture of phase conjugations, specified by its Schur symbol. -/
structure PhaseMixture (n ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  phase : ι → n → ℂ
  nonnegative : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1
  unit : ∀ i x, ‖phase i x‖ = 1

noncomputable def PhaseMixture.symbol {n ι : Type*} [Fintype ι]
    (C : PhaseMixture n ι) : Matrix n n ℂ :=
  fun x y => ∑ i, (C.weight i : ℂ) * (C.phase i x * star (C.phase i y))

noncomputable def PhaseMixture.product {n ι : Type*} [Fintype ι]
    (C : PhaseMixture n ι) : PhaseMixture (n × n) (ι × ι) where
  weight i := C.weight i.1 * C.weight i.2
  phase i x := C.phase i.1 x.1 * C.phase i.2 x.2
  nonnegative i := mul_nonneg (C.nonnegative _) (C.nonnegative _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, C.total]
  unit i x := by simp [C.unit]

noncomputable def PhaseMixture.blend {n ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : PhaseMixture n ι) (B : PhaseMixture n κ) (t : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : PhaseMixture n (ι ⊕ κ) where
  weight := Sum.elim (fun i => t * A.weight i) (fun j => (1 - t) * B.weight j)
  phase := Sum.elim A.phase B.phase
  nonnegative i := by
    cases i with
    | inl i => exact mul_nonneg ht (A.nonnegative i)
    | inr i => exact mul_nonneg (sub_nonneg.mpr ht1) (B.nonnegative i)
  total := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
      A.total, B.total, mul_one]
    ring
  unit i x := by cases i <;> simp [A.unit, B.unit]

theorem PhaseMixture.product_symbol {n ι : Type*} [Fintype ι]
    (C : PhaseMixture n ι) :
    C.product.symbol = C.symbol ⊗ₖ C.symbol := by
  ext x y
  simp only [PhaseMixture.product, PhaseMixture.symbol, Matrix.kroneckerMap_apply,
    Complex.ofReal_mul, star_mul', Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem PhaseMixture.blend_symbol {n ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : PhaseMixture n ι) (B : PhaseMixture n κ) (t : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (A.blend B t ht ht1).symbol = t • A.symbol + (1 - t) • B.symbol := by
  ext i j
  simp [PhaseMixture.blend, PhaseMixture.symbol, Fintype.sum_sum_type,
    Complex.real_smul, Complex.ofReal_sub, Finset.mul_sum, mul_assoc]

theorem PhaseMixture.diagonal_unitary {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] (C : PhaseMixture n ι) (i : ι) :
    diagonal (C.phase i) * (diagonal (C.phase i))ᴴ = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases h : x = y
  · subst y
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, C.unit]
  · simp [h]

theorem PhaseMixture.action {n ι m : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [Fintype m] [DecidableEq m] (C : PhaseMixture n ι)
    (X : Matrix (n × m) (n × m) ℂ) :
    schurWithAncilla C.symbol X = ∑ i, (C.weight i : ℂ) •
      ((diagonal (C.phase i) ⊗ₖ (1 : Matrix m m ℂ)) * X *
        (diagonal (C.phase i) ⊗ₖ (1 : Matrix m m ℂ))ᴴ) := by
  have h (i : ι) : diagonal (C.phase i) ⊗ₖ (1 : Matrix m m ℂ) =
      diagonal (fun x : n × m => C.phase i x.1) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp
  simp_rw [h, Matrix.diagonal_conjTranspose]
  ext x y
  simp only [PhaseMixture.symbol, schurWithAncilla, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

noncomputable def baseSymbol (a : ℝ) : Matrix Base Base ℂ :=
  a • ((2 : ℂ) • tetraP) + (1 - a) • ((2 : ℂ) • (1 - tetraP))

noncomputable def sectorSymbol (v : Sectors) : Matrix TwoUses TwoUses ℂ :=
  v.pp • ((4 : ℂ) • (tetraP ⊗ₖ tetraP)) +
  v.pq • ((4 : ℂ) • (tetraP ⊗ₖ (1 - tetraP))) +
  v.qp • ((4 : ℂ) • ((1 - tetraP) ⊗ₖ tetraP)) +
  v.qq • ((4 : ℂ) • ((1 - tetraP) ⊗ₖ (1 - tetraP)))

noncomputable def q : ℝ := (2 + Real.sqrt 3) / 4

private theorem half_le_q : 1 / 2 ≤ q := by
  unfold q
  linarith [Real.sqrt_nonneg 3]

theorem baseSymbol_tensor (a : ℝ) :
    baseSymbol a ⊗ₖ baseSymbol a = sectorSymbol (productWeights a) := by
  ext i j
  simp [baseSymbol, sectorSymbol, productWeights, Complex.real_smul,
    Complex.ofReal_sub]
  ring

theorem sectorSymbol_blend (t : ℝ) (v w : Sectors) :
    sectorSymbol (mix t v w) = t • sectorSymbol v + (1 - t) • sectorSymbol w := by
  ext i j
  simp [sectorSymbol, mix, Complex.real_smul, Complex.ofReal_sub]
  ring

noncomputable def bellMixture : PhaseMixture TwoUses (Fin 12) where
  weight := fun _ => 1 / 12
  phase := tetraCollectivePhase
  nonnegative _ := by norm_num
  total := by norm_num
  unit := tetraCollectivePhase_unit

theorem bellMixture_symbol : bellMixture.symbol = sectorSymbol (bellWeights q) := by
  have h := tetraCollectivePhase_sector_identity
  have hb : bellMixture.symbol =
      (fun x y => ∑ r, (1 / 12 : ℂ) *
        (tetraCollectivePhase r x * star (tetraCollectivePhase r y))) := by
    ext i j
    simp only [PhaseMixture.symbol, bellMixture, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [hb, h]
  ext i j
  change (2 + rootThree) * (tetraP i.1 j.1 * tetraP i.2 j.2) +
    (2 - rootThree) * ((1 - tetraP) i.1 j.1 * (1 - tetraP) i.2 j.2) = _
  simp only [sectorSymbol, bellWeights, q, rootThree, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Matrix.kroneckerMap_apply,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_zero, Complex.ofReal_ofNat]
  ring

noncomputable def thresholdMixture : PhaseMixture Base (Fin 4) where
  weight := fun _ => 1 / 4
  phase k i := phaseMatrix tetraH i k
  nonnegative _ := by norm_num
  total := by norm_num
  unit k i := phaseMatrix_entry_norm tetraH tetraH_diag tetraH_offdiag_norm i k

private theorem baseSymbol_affine (a : ℝ) :
    baseSymbol a = 1 + (2 * a - 1) • tetraH := by
  have h : (2 : ℂ) • tetraP = 1 + tetraH := tetraGram_eq_two_smul_tetraP.symm
  ext i j
  rw [show baseSymbol a = a • (1 + tetraH) + (1 - a) •
      ((2 : ℂ) • (1 - tetraP)) from by simp only [baseSymbol, h]]
  have hp := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_one] at hp ⊢
  linear_combination -((1 : ℂ) - a) * hp

theorem baseSymbol_dephasing (noise : ℝ) :
    baseSymbol (1 - noise / 2) = (1 - noise) • tetraGram + noise • (1 : Matrix Base Base ℂ) := by
  rw [baseSymbol_affine, tetraGram]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem thresholdMixture_symbol : thresholdMixture.symbol = baseSymbol q := by
  have h := phaseMatrix_outer_average tetraH tetraH_herm tetraH_sq
  rw [show thresholdMixture.symbol = _ from by
    ext i j
    simpa [thresholdMixture, PhaseMixture.symbol, phaseOuter, Matrix.sum_apply]
      using congrFun (congrFun h i) j, baseSymbol_affine]
  ext i j
  simp only [q, rootThree, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- The twelve Bell phases and sixteen product phases, with exact weights. -/
noncomputable def belowThresholdMixture (b : ℝ) (hb : 0 ≤ b) (hq : b ≤ 1 - q) :
    PhaseMixture TwoUses ((Fin 4 × Fin 4) ⊕ Fin 12) :=
  let hp := (blend_feasible_and_matches _ _ half_le_q hb hq).1
  thresholdMixture.product.blend bellMixture (mixtureWeight q b) hp.1 hp.2

theorem belowThresholdMixture_symbol (b : ℝ) (hb : 0 ≤ b) (hq : b ≤ 1 - q) :
    (belowThresholdMixture b hb hq).symbol = sectorSymbol (competitor q b) := by
  rw [belowThresholdMixture, PhaseMixture.blend_symbol, PhaseMixture.product_symbol,
    thresholdMixture_symbol, baseSymbol_tensor, bellMixture_symbol, ← sectorSymbol_blend]
  rfl

private theorem complement_herm : (1 - tetraP)ᴴ = 1 - tetraP := by
  simp [tetraP_herm]

private theorem complement_sq : (1 - tetraP) * (1 - tetraP) = 1 - tetraP := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, tetraP_sq, sub_self, sub_zero]

private theorem complement_diag (i : Base) : (1 - tetraP) i i = 1 / 2 := by
  simp [tetraP_diag]
  norm_num

private theorem sector_correlation (R : Matrix Base Base ℂ) (hR : Rᴴ = R)
    (hR2 : R * R = R) (hd : ∀ i, R i i = 1 / 2) :
    ((4 : ℂ) • (R ⊗ₖ R)).PosSemidef ∧ ∀ i, ((4 : ℂ) • (R ⊗ₖ R)) i i = 1 := by
  have h : (R ⊗ₖ R).PosSemidef := by
    simpa only [Matrix.conjTranspose_kronecker, hR, ← Matrix.mul_kronecker_mul, hR2]
      using Matrix.posSemidef_self_mul_conjTranspose (R ⊗ₖ R)
  constructor
  · change ((4 : ℝ) • (R ⊗ₖ R)).PosSemidef
    exact h.smul (by norm_num)
  · intro i
    simp [hd]
    norm_num

private theorem nuclearNorm_neg_le {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : nuclearNorm (-X) ≤ nuclearNorm X := by
  apply nuclearNorm_le
  intro Y hY
  have hn : IsContraction (-Y) := by simpa [IsContraction] using hY
  rw [show tracePair Y (-X) = tracePair (-Y) X by simp [tracePair]]
  exact tracePair_le_nuclearNorm hn

private theorem residual_action {m : Type*} [Fintype m] [DecidableEq m]
    (b : ℝ) (hb : 0 ≤ b) (hq : b ≤ 1 - q)
    (X : Matrix (TwoUses × m) (TwoUses × m) ℂ) :
    schurWithAncilla (baseSymbol (1 - b) ⊗ₖ baseSymbol (1 - b)) X -
        schurWithAncilla (belowThresholdMixture b hb hq).symbol X =
      (1 - b - q) • (
        schurWithAncilla ((4 : ℂ) • (tetraP ⊗ₖ tetraP)) X -
        schurWithAncilla ((4 : ℂ) • ((1 - tetraP) ⊗ₖ (1 - tetraP))) X) := by
  rw [baseSymbol_tensor, belowThresholdMixture_symbol, (competitor_geometry q b half_le_q hb hq).2.2]
  ext i j
  simp [schurWithAncilla, sectorSymbol, productWeights, Complex.real_smul,
    Complex.ofReal_sub]
  ring

/-- The certified Bell/product phase mixture gives the below-threshold bound
on the entire finite-ancilla nuclear unit ball. -/
theorem belowThreshold_upper {m : Type*} [Fintype m] [DecidableEq m]
    (b : ℝ) (hb : 0 ≤ b) (hq : b ≤ 1 - q)
    (X : Matrix (TwoUses × m) (TwoUses × m) ℂ) (hX : nuclearNorm X ≤ 1) :
    nuclearNorm (schurWithAncilla (baseSymbol (1 - b) ⊗ₖ baseSymbol (1 - b)) X -
        schurWithAncilla (belowThresholdMixture b hb hq).symbol X) ≤ 2 * (1 - b - q) := by
  obtain ⟨hP, hPd⟩ := sector_correlation tetraP tetraP_herm tetraP_sq tetraP_diag
  obtain ⟨hQ, hQd⟩ := sector_correlation (1 - tetraP) complement_herm complement_sq complement_diag
  let A := schurWithAncilla ((4 : ℂ) • (tetraP ⊗ₖ tetraP)) X
  let B := schurWithAncilla ((4 : ℂ) • ((1 - tetraP) ⊗ₖ (1 - tetraP))) X
  have hn : 0 ≤ 1 - b - q := by linarith
  rw [residual_action b hb hq, nuclearNorm_real_smul _ hn]
  change (1 - b - q) * nuclearNorm (A - B) ≤ _
  have hA : nuclearNorm A ≤ 1 :=
    (schurWithAncilla_nuclearNorm_contraction _ hP hPd X).trans hX
  have hB : nuclearNorm B ≤ 1 :=
    (schurWithAncilla_nuclearNorm_contraction _ hQ hQd X).trans hX
  have hab : nuclearNorm (A - B) ≤ 2 := by
    rw [sub_eq_add_neg]
    have h := (nuclearNorm_add_le A (-B)).trans
      (add_le_add hA ((nuclearNorm_neg_le B).trans hB))
    linarith
  rw [mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hab hn

/-- On or above threshold, take the product of the one-use phase
interpolants. Below it, take the certified 28-term Bell/product mixture. -/
theorem physical_upper
    (noise : ℝ) (h0 : 0 ≤ noise) (h1 : noise ≤ 1) :
    ∃ (ι : Type) (inst : Fintype ι), letI := inst
      ∃ C : PhaseMixture TwoUses ι,
        ∀ (m : Type*) [Fintype m] [DecidableEq m]
          (X : Matrix (TwoUses × m) (TwoUses × m) ℂ), nuclearNorm X ≤ 1 →
          nuclearNorm (schurWithAncilla
              (baseSymbol (1 - noise / 2) ⊗ₖ baseSymbol (1 - noise / 2)) X -
            schurWithAncilla C.symbol X) ≤ max 0 (1 - Real.sqrt 3 / 2 - noise) := by
  by_cases h : noise / 2 ≤ 1 - q
  · have hb : 0 ≤ noise / 2 := by linarith
    refine ⟨_, inferInstance, belowThresholdMixture (noise / 2) hb h, ?_⟩
    intro m _ _ X hX
    have hval : 2 * (1 - noise / 2 - q) = 1 - Real.sqrt 3 / 2 - noise := by
      unfold q
      ring
    exact (belowThreshold_upper _ hb h X hX).trans (by rw [hval]; exact le_max_right _ _)
  · let t := (1 - noise) / (Real.sqrt 3 / 2)
    have hden : 0 < Real.sqrt 3 / 2 := by positivity
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h1) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by unfold q at h; linarith)
    obtain ⟨p, z, hp, hsum, hz, hsymbol⟩ := phaseMatrix_convex_decomposition
      tetraH tetraH_herm tetraH_sq tetraH_diag tetraH_offdiag_norm t ht0 ht1
    let C : PhaseMixture Base (Fin 4 ⊕ Fin 4) := ⟨p, z, hp, hsum, hz⟩
    have hc : C.symbol = baseSymbol (1 - noise / 2) := by
      have ht : (t : ℂ) * rootThree / 2 = (1 - noise : ℝ) := by
        have hh : t * (Real.sqrt 3 / 2) = 1 - noise :=
          div_mul_cancel₀ _ hden.ne'
        simpa only [rootThree, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_ofNat, mul_div_assoc] using
            congrArg (fun x : ℝ => (x : ℂ)) hh
      rw [baseSymbol_affine]
      have hsum' : C.symbol = ∑ j, (p j : ℂ) • phaseOuter (z j) := by
        ext i j
        simp [C, PhaseMixture.symbol, phaseOuter, Matrix.sum_apply]
      rw [hsum', hsymbol]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ht,
        Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    refine ⟨_, inferInstance, C.product, ?_⟩
    intro m _ _ X _
    rw [PhaseMixture.product_symbol, hc, sub_self, nuclearNorm_zero]
    exact le_max_left _ _

end FixedMarginal.CollectiveUpper
