import ChannelEffects
import PhaseMixtureRecovery
import IntegrationCheck

/-! An unhalved diamond lower bound for the tensor cube of the tetrahedral
radial Schur channel against unrestricted finite mixed-unitary channels. -/

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder

namespace ChannelFinalBridge

open FixedMarginal FixedMarginal.SaturatedChannelBridge FixedMarginal.TraceDual
open FixedMarginal.PhaseMixtureRecovery ChannelEffects

/-- The three-use symbol, ordered as four levels times four levels times four levels. -/
noncomputable def targetSymbol (a : ℝ) : CubeMatrix :=
  radialSymbol (2*a-1) ⊗ₖ (radialSymbol (2*a-1) ⊗ₖ radialSymbol (2*a-1))

/-- There is no restriction on the matrix action of a competitor within the 64 levels. -/
structure Competitor (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  unitary : ι → CubeMatrix
  nonnegative : ∀ j, 0 ≤ weight j
  total : ∑ j, weight j = 1
  unitary_right : ∀ j, unitary j * (unitary j)ᴴ = 1

variable {ι : Type*} [Fintype ι]
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Apply a mixed unitary on the entire system while retaining an arbitrary ancilla. -/
noncomputable def mixAction (C : Competitor ι)
    (X : Matrix (Index × m) (Index × m) ℂ) : Matrix (Index × m) (Index × m) ℂ :=
  ∑ j, C.weight j •
    ((C.unitary j ⊗ₖ (1 : Matrix m m ℂ)) * X * (C.unitary j ⊗ₖ (1 : Matrix m m ℂ))ᴴ)

theorem targetSymbol_correlation (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1) :
    (targetSymbol a).PosSemidef ∧ ∀ i, targetSymbol a i i = 1 := by
  have ht : 0 ≤ 2*a-1 := by
    unfold tetraSliceQ at ha
    linarith [Real.sqrt_nonneg 3]
  have ht1 : 2*a-1 ≤ 1 := by linarith
  obtain ⟨hpos, hdiag⟩ := radialSymbol_correlation (2*a-1) ht ht1
  constructor
  · obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpos.nonneg
    rw [Matrix.star_eq_conjTranspose] at hB
    have hGram : targetSymbol a = (B ⊗ₖ (B ⊗ₖ B))ᴴ * (B ⊗ₖ (B ⊗ₖ B)) := by
      simp only [targetSymbol, hB, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [hGram]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · rintro ⟨i, j, k⟩
    simp [targetSymbol, Matrix.kroneckerMap_apply, hdiag]

private theorem cardIndex : Fintype.card Index = 64 := by
  norm_num [Index, Fintype.card_prod]

theorem target_positive (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1) :
    (targetOutput a).PosSemidef :=
  schurWithAncilla_posSemidef (targetSymbol_correlation a ha ha1).1 thirdUseDensity_positive

theorem target_trace (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1) :
    (targetOutput a).trace = 1 :=
  (schurWithAncilla_trace (targetSymbol_correlation a ha ha1).2 _).trans
    (thirdUseDensity_trace cardIndex)

private theorem mix_at_choi (C : Competitor ι) :
    mixAction C (thirdUseDensity : Choi) =
      ∑ j, C.weight j • thirdUseUnitaryOutput (C.unitary j) := rfl

private theorem mix_choi_positive (C : Competitor ι) :
    (mixAction C (thirdUseDensity : Choi)).PosSemidef := by
  rw [mix_at_choi]
  apply Matrix.nonneg_iff_posSemidef.mp
  exact Finset.sum_nonneg (fun j _ =>
    ((choi_unitary_positive (C.unitary j)).smul (C.nonnegative j)).nonneg)

private theorem mix_choi_trace (C : Competitor ι) :
    (mixAction C (thirdUseDensity : Choi)).trace = 1 := by
  rw [mix_at_choi]
  simp [Matrix.trace_sum, Matrix.trace_smul, choi_unitary_trace _ (C.unitary_right _),
    Complex.real_smul, ← Complex.ofReal_sum, C.total]

private theorem physical_sector_eq (z : Index → ℂ) (s : Sector) :
    ChannelCompact.sectorImage sectorProjection z s =
      phaseSector (fun i j k => z (i,j,k)) s := by
  simp only [ChannelCompact.sectorImage, phaseSector, cubeExpectation, Matrix.mulVec, dotProduct,
    Finset.mul_sum, starRingEnd_apply, mul_assoc]
  rfl

private theorem recovered_mem (d : Index → ℂ) (hd : ∀ i, ‖d i‖ ≤ 1) :
    recoveredSector d ∈ ChannelCompact.phaseMixtures sectorProjection := by
  classical
  obtain ⟨z, hz, hzsum⟩ := recoveredSector_is_phase_mixture d hd
  let flat : (Index → Bool) → Index → ℂ := fun ε i => z ε i.1 i.2.1 i.2.2
  refine ChannelCompact.mem_phaseMixtures.mpr
    ⟨Index → Bool, inferInstance, fun _ => phaseWeight Index, flat,
      fun _ => phaseWeight_nonneg Index, phaseWeight_total Index, ?_, ?_⟩
  · intro ε
    apply Set.mem_univ_pi.mpr
    rintro ⟨i, j, k⟩
    simpa [flat, Metric.mem_sphere, dist_zero_right] using hz ε i j k
  · funext s
    simpa [Finset.sum_apply, physical_sector_eq, flat, mixedPhaseSector] using hzsum s

theorem mixed_recovered_mem (w : ι → ℝ) (d : ι → Index → ℂ)
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1) (hd : ∀ j i, ‖d j i‖ ≤ 1) :
    (∑ j, w j • recoveredSector (d j)) ∈ ChannelCompact.phaseMixtures sectorProjection :=
  (convex_convexHull ℝ _).sum_mem (fun j _ => hw j) hsum
    (fun j _ => recovered_mem (d j) (hd j))

private theorem unitary_sector_recovered (U : CubeMatrix) (hU : U * Uᴴ = 1) :
    (fun s => born (effect s) (thirdUseUnitaryOutput U)) =
      recoveredSector (fun i => U i i) := by
  funext s
  simpa [recoveredSector, Complex.sq_norm] using unitary_sector_probability U hU s

/-- The physical eight-sector outcome law of every unrestricted finite
mixed-unitary competitor lies in the same compact phase-law hull. -/
theorem mixed_sector_mem (C : Competitor ι) :
    (fun s => born (effect s) (mixAction C (thirdUseDensity : Choi))) ∈
      ChannelCompact.phaseMixtures sectorProjection := by
  let d : ι → Index → ℂ := fun j i => C.unitary j i i
  have he : (fun s => born (effect s) (mixAction C (thirdUseDensity : Choi))) =
      ∑ j, C.weight j • recoveredSector (d j) := by
    funext s
    simp only [mix_at_choi, born_mixture, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    have h := congrFun (unitary_sector_recovered (C.unitary j) (C.unitary_right j)) s
    rw [h]
  rw [he]
  exact mixed_recovered_mem C.weight d C.nonnegative C.total
    (fun j => unitary_diagonal_norm_le_one (C.unitary j) (C.unitary_right j))

/-- The attained phase-law infimum uniformly bounds the normalized Choi output
separation for every competitor, with the same constant for every support size. -/
theorem phase_infimum_le_choi (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1)
    (C : Competitor ι) :
    sInf (ChannelCompact.sectorDistance (targetSector a) '' ChannelCompact.phaseMixtures sectorProjection)
      ≤ nuclearNorm (schurWithAncilla (targetSymbol a) (thirdUseDensity : Choi) -
          mixAction C (thirdUseDensity : Choi)) := by
  let v : ChannelCompact.Table := fun s => born (effect s) (mixAction C (thirdUseDensity : Choi))
  have hv : v ∈ ChannelCompact.phaseMixtures sectorProjection := mixed_sector_mem C
  have hbdd : BddBelow (ChannelCompact.sectorDistance (targetSector a) ''
      ChannelCompact.phaseMixtures sectorProjection) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine (csInf_le hbdd ⟨v, hv, rfl⟩).trans ?_
  change _ ≤ nuclearNorm (targetOutput a - mixAction C (thirdUseDensity : Choi))
  simpa only [ChannelCompact.sectorDistance, v, target_sector_probability] using
    sector_l1_le_nuclearNorm (targetOutput a) (mixAction C (thirdUseDensity : Choi))
      (target_positive a ha ha1) (mix_choi_positive C) (target_trace a ha ha1) (mix_choi_trace C)

/-- Explicit unit-nuclear-norm witness, independent of the chosen competitor. -/
theorem normalized_choi_uniform_strict (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1) :
    ∃ lower : ℝ, 2 * (a - tetraSliceQ) < lower ∧
      nuclearNorm (thirdUseDensity : Choi) = 1 ∧
      ∀ (ι : Type*) [Fintype ι] (C : Competitor ι),
      lower ≤ nuclearNorm (schurWithAncilla (targetSymbol a) (thirdUseDensity : Choi) -
          mixAction C (thirdUseDensity : Choi)) := by
  obtain ⟨_, _, _, hstrict⟩ := ChannelCompact.tetrahedral_strict_phase_infimum a ha ha1
  exact ⟨_, hstrict, thirdUseDensity_nuclearNorm cardIndex, fun _ _ C =>
    phase_infimum_le_choi a ha ha1 C⟩

#print axioms normalized_choi_uniform_strict


/-- The diamond variational set uses all finite ancillas and all complex inputs
of nuclear norm at most one. Restricting ancillas to Type includes every finite
dimension via Fin k. -/
def diamondValues (a : ℝ) (C : Competitor ι) : Set ℝ :=
  { e | ∃ (k : Type) (hk : Fintype k) (dk : DecidableEq k), letI := hk; letI := dk
    ∃ X : Matrix (Index × k) (Index × k) ℂ, nuclearNorm X ≤ 1 ∧
      nuclearNorm (schurWithAncilla (targetSymbol a) X - mixAction C X) = e }

noncomputable def diamondDistance (a : ℝ) (C : Competitor ι) : ℝ :=
  sSup (diamondValues a C)

private theorem target_nuclear_le (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1)
    (X : Matrix (Index × m) (Index × m) ℂ) :
    nuclearNorm (schurWithAncilla (targetSymbol a) X) ≤ nuclearNorm X := by
  have hcorr := targetSymbol_correlation a ha ha1
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hcorr.1.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  let Bbar := B.map (starRingEnd ℂ)
  have hc : (targetSymbol a).map (starRingEnd ℂ) = Bbarᴴ * Bbar := by
    rw [hB, Matrix.map_mul, ← Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl)]
  have hdiag (i : Index) : (Bbarᴴ * Bbar) i i = 1 := by
    rw [← hc]
    simp [Matrix.map_apply, hcorr.2]
  let G : Matrix (Index × m) (Index × m) ℂ := fun i j => targetSymbol a i.1 j.1
  change nuclearNorm (TraceDual.schur G X) ≤ nuclearNorm X
  apply nuclearNorm_schur_le
  intro Y hY
  change IsContraction (schurWithAncilla ((targetSymbol a).map (starRingEnd ℂ)) Y)
  rw [hc]
  exact schurWithAncilla_gram_operator_contraction _ hdiag Y hY

private theorem nuclearNorm_unitary_conj_le {n : Type*} [Fintype n] [DecidableEq n]
    (V X : Matrix n n ℂ) (hV : V * Vᴴ = 1) :
    nuclearNorm (V * X * Vᴴ) ≤ nuclearNorm X := by
  apply nuclearNorm_transfer (fun Z => V * Z * Vᴴ) (fun Y => Vᴴ * Y * V) _ _ X
  · intro Y Z
    unfold tracePair
    congr 1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      (Yᴴ * (V * Z * Vᴴ)).trace = ((Yᴴ * V * Z) * Vᴴ).trace := by
        simp only [Matrix.mul_assoc]
      _ = (Vᴴ * (Yᴴ * V * Z)).trace := Matrix.trace_mul_comm _ _
      _ = ((Vᴴ * (Yᴴ * V)) * Z).trace := by simp only [Matrix.mul_assoc]
  · intro Y hY
    unfold IsContraction at *
    have he : (Vᴴ * Y * V)ᴴ * (Vᴴ * Y * V) =
        Vᴴ * (Yᴴ * (V * Vᴴ) * Y) * V := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [he, hV, Matrix.mul_one]
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_eq_one_comm.mp hV]
      using hY.conjTranspose_mul_mul_same V

private theorem mix_nuclear_le (C : Competitor ι)
    (X : Matrix (Index × m) (Index × m) ℂ) : nuclearNorm (mixAction C X) ≤ nuclearNorm X := by
  let V := fun j => C.unitary j ⊗ₖ (1 : Matrix m m ℂ)
  have hV (j : ι) : V j * (V j)ᴴ = 1 := by
    simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, C.unitary_right, Matrix.one_mul, Matrix.one_kronecker_one]
  apply nuclearNorm_le
  intro Y hY
  have sum_pair (f : ι → Matrix (Index × m) (Index × m) ℂ) :
      tracePair Y (∑ j, f j) = ∑ j, tracePair Y (f j) := by
    simp [tracePair, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  change tracePair Y (∑ j, C.weight j • (V j * X * (V j)ᴴ)) ≤ _
  rw [sum_pair]
  simp_rw [tracePair_real_smul]
  calc
    _ ≤ ∑ j, C.weight j * nuclearNorm X := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        ((tracePair_le_nuclearNorm hY).trans (nuclearNorm_unitary_conj_le _ X (hV j)))
        (C.nonnegative j)
    _ = _ := by rw [← Finset.sum_mul, C.total, one_mul]

private theorem nuclearNorm_neg_le {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : nuclearNorm (-X) ≤ nuclearNorm X := by
  apply nuclearNorm_transfer Neg.neg Neg.neg _ _ X
  · intro Y Z
    simp [tracePair]
  · intro Y hY
    simpa [IsContraction] using hY

theorem diamondValues_bddAbove (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1)
    (C : Competitor ι) : BddAbove (diamondValues a C) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨k, hk, dk, X, hX, rfl⟩
  letI := hk
  letI := dk
  rw [sub_eq_add_neg]
  refine (nuclearNorm_add_le _ _).trans ?_
  have ht := target_nuclear_le a ha ha1 X
  have hc := (nuclearNorm_neg_le (mixAction C X)).trans (mix_nuclear_le C X)
  linarith

/-- The fixed Choi experiment is one admissible point of the full diamond supremum. -/
theorem choi_le_diamond (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1)
    (C : Competitor ι) :
    nuclearNorm (schurWithAncilla (targetSymbol a) (thirdUseDensity : Choi) -
        mixAction C (thirdUseDensity : Choi)) ≤ diamondDistance a C := by
  apply le_csSup (diamondValues_bddAbove a ha ha1 C)
  exact ⟨Index, inferInstance, inferInstance, thirdUseDensity,
    (thirdUseDensity_nuclearNorm cardIndex).le, rfl⟩

/-- A single strictly improved diamond lower bound for all finite mixtures of
arbitrary 64-dimensional unitaries. The constant depends only on a. -/
theorem diamond_uniform_strict (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1) :
    ∃ lower : ℝ, 2 * (a - tetraSliceQ) < lower ∧
      ∀ (ι : Type*) [Fintype ι] (C : Competitor ι), lower ≤ diamondDistance a C := by
  obtain ⟨lower, hs, _, hw⟩ := normalized_choi_uniform_strict a ha ha1
  exact ⟨lower, hs, fun ι _ C => (hw ι C).trans (choi_le_diamond a ha ha1 C)⟩

def attainableDiamonds (a : ℝ) : Set ℝ :=
  { e | ∃ (k : Type) (hk : Fintype k) (C : @Competitor k hk), diamondDistance a C = e }

noncomputable def unrestrictedDiamondInf (a : ℝ) : ℝ :=
  sInf (attainableDiamonds a)

private theorem attainableDiamonds_nonempty (a : ℝ) : (attainableDiamonds a).Nonempty := by
  let C : Competitor Unit :=
    ⟨fun _ => 1, fun _ => 1, fun _ => zero_le_one, by simp, by simp⟩
  exact ⟨diamondDistance a C, Unit, inferInstance, C, rfl⟩

/-- Strict gap for the actual infimum of the unrestricted finite mixed-unitary
diamond variational distances. -/
theorem unrestrictedDiamond_strict (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1) :
    2 * (a - tetraSliceQ) < unrestrictedDiamondInf a := by
  obtain ⟨lower, hs, h⟩ := diamond_uniform_strict a ha ha1
  refine hs.trans_le (le_csInf (attainableDiamonds_nonempty a) ?_)
  rintro _ ⟨k, hk, C, rfl⟩
  letI := hk
  exact h k C

/-- Physical dephasing threshold: the radial
Schur symbol is radialSymbol (1 - noise) at each use. -/
noncomputable def noiseThreshold : ℝ := 1 - Real.sqrt 3 / 2

/-- Noise strictly below the one-use threshold. The lower bound exceeds the
one-use diamond gap throughout the physical interval. -/
theorem below_noiseThreshold (noise : ℝ) (hn : 0 ≤ noise) (h : noise < noiseThreshold) :
    noiseThreshold - noise < unrestrictedDiamondInf (1 - noise / 2) := by
  have ha : tetraSliceQ < 1 - noise / 2 := by
    unfold tetraSliceQ noiseThreshold at *
    linarith
  have ha1 : 1 - noise / 2 ≤ 1 := by linarith
  have hw := unrestrictedDiamond_strict (1 - noise / 2) ha ha1
  convert hw using 1
  unfold tetraSliceQ noiseThreshold
  ring

theorem below_noiseThreshold_oneUseGap (noise : ℝ)
    (hn : 0 ≤ noise) (h : noise < noiseThreshold) :
    radialGap (1 - noise) < unrestrictedDiamondInf (1 - noise / 2) := by
  have hnonneg : 0 ≤ 1 - noise - Real.sqrt 3 / 2 := by
    unfold noiseThreshold at h
    linarith
  rw [radialGap, max_eq_right hnonneg]
  have hgap : 1 - noise - Real.sqrt 3 / 2 = noiseThreshold - noise := by
    unfold noiseThreshold
    ring
  rw [hgap]
  exact below_noiseThreshold noise hn h

#print axioms diamond_uniform_strict
#print axioms unrestrictedDiamond_strict
#print axioms below_noiseThreshold
#print axioms below_noiseThreshold_oneUseGap

end ChannelFinalBridge
