import ChannelPadding
import FixedMarginal.CollectiveDistance

open Matrix
open scoped Matrix Kronecker BigOperators ComplexOrder MatrixOrder

namespace PaddedDiamond

open FixedMarginal FixedMarginal.TraceDual FixedMarginal.SaturatedChannelBridge
open ChannelPadding (Spectators paddedDensity paddedTarget paddedMix spectatorSymbol)

abbrev System (k : ℕ) := Index × Spectators k

structure Competitor (k : ℕ) (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  unitary : ι → Matrix (System k) (System k) ℂ
  nonnegative : ∀ j, 0 ≤ weight j
  total : ∑ j, weight j = 1
  unitary_right : ∀ j, unitary j * (unitary j)ᴴ = 1

variable {k : ℕ} {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]

noncomputable def target (a : ℝ) (k : ℕ) : Matrix (System k) (System k) ℂ :=
  ChannelFinalBridge.targetSymbol a ⊗ₖ spectatorSymbol a k

noncomputable def action (C : Competitor k ι)
    (X : Matrix (System k × m) (System k × m) ℂ) : Matrix (System k × m) (System k × m) ℂ :=
  ∑ j, C.weight j •
    ((C.unitary j ⊗ₖ (1 : Matrix m m ℂ)) * X * (C.unitary j ⊗ₖ (1 : Matrix m m ℂ))ᴴ)

private theorem spectator_positive (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1) (k : ℕ) :
    (spectatorSymbol a k).PosSemidef := by
  have ht : 0 ≤ 2*a-1 := by
    unfold tetraSliceQ at ha
    linarith [Real.sqrt_nonneg 3]
  obtain ⟨hpos, _⟩ := radialSymbol_correlation (2*a-1) ht (by linarith)
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpos.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  let T : Matrix (Spectators k) (Spectators k) ℂ := fun x y => ∏ i, B (x i) (y i)
  have hg : spectatorSymbol a k = Tᴴ * T := by
    ext x y
    simp only [spectatorSymbol, hB, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro z _
    simp only [T, star_prod, Finset.prod_mul_distrib]
  rw [hg]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem target_correlation (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1) (k : ℕ) :
    (target a k).PosSemidef ∧ ∀ i, target a k i i = 1 := by
  obtain ⟨hp, hd⟩ := ChannelFinalBridge.targetSymbol_correlation a ha ha1
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (spectator_positive a ha ha1 k).nonneg
  rw [Matrix.star_eq_conjTranspose] at hB hD
  constructor
  · rw [target, hB, hD, Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · intro i
    simp [target, Matrix.kroneckerMap_apply, hd, ChannelPadding.spectatorSymbol_diag]

private theorem target_nuclear_le (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1)
    (X : Matrix (System k × m) (System k × m) ℂ) :
    nuclearNorm (schurWithAncilla (target a k) X) ≤ nuclearNorm X := by
  have hcorr := target_correlation a ha ha1 k
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hcorr.1.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  let Bbar := B.map (starRingEnd ℂ)
  have hc : (target a k).map (starRingEnd ℂ) = Bbarᴴ * Bbar := by
    rw [hB, Matrix.map_mul, ← Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl)]
  have hdiag (i : System k) : (Bbarᴴ * Bbar) i i = 1 := by
    rw [← hc]
    simp [Matrix.map_apply, hcorr.2]
  let G : Matrix (System k × m) (System k × m) ℂ := fun i j => target a k i.1 j.1
  change nuclearNorm (TraceDual.schur G X) ≤ nuclearNorm X
  apply nuclearNorm_schur_le
  intro Y hY
  change IsContraction (schurWithAncilla ((target a k).map (starRingEnd ℂ)) Y)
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

private theorem mix_nuclear_le (C : Competitor k ι)
    (X : Matrix (System k × m) (System k × m) ℂ) : nuclearNorm (action C X) ≤ nuclearNorm X := by
  let V := fun j => C.unitary j ⊗ₖ (1 : Matrix m m ℂ)
  have hV (j : ι) : V j * (V j)ᴴ = 1 := by
    simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, C.unitary_right, Matrix.one_mul, Matrix.one_kronecker_one]
  apply nuclearNorm_le
  intro Y hY
  have sum_pair (f : ι → Matrix (System k × m) (System k × m) ℂ) :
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

/-- All finite-reference tests. The actual witness uses the reference Index
with 64 elements. Every standard reference Fin m is included. -/
def values (a : ℝ) (C : Competitor k ι) : Set ℝ :=
  { e | ∃ (m : Type) (hm : Fintype m) (dm : DecidableEq m), letI := hm; letI := dm
    ∃ X : Matrix (System k × m) (System k × m) ℂ, nuclearNorm X ≤ 1 ∧
      nuclearNorm (schurWithAncilla (target a k) X - action C X) = e }

noncomputable def distance (a : ℝ) (C : Competitor k ι) : ℝ := sSup (values a C)

theorem values_bddAbove (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1)
    (C : Competitor k ι) : BddAbove (values a C) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨m, hm, dm, X, hX, rfl⟩
  letI := hm
  letI := dm
  rw [sub_eq_add_neg]
  refine (nuclearNorm_add_le _ _).trans ?_
  have ht := target_nuclear_le a ha ha1 X
  have hc := (nuclearNorm_neg_le (action C X)).trans (mix_nuclear_le C X)
  linarith

noncomputable def commonMargin (a : ℝ) : ℝ :=
  sInf (ChannelCompact.sectorDistance (targetSector a) '' ChannelCompact.phaseMixtures sectorProjection)

theorem commonMargin_le_distance (k : ℕ) (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1)
    (C : Competitor k ι) : commonMargin a ≤ distance a C := by
  let s : Spectators k := fun _ => 0
  obtain ⟨hX, _, hlo⟩ := ChannelPadding.tensorPower_choi_lower k a ha ha1
    C.weight C.unitary C.nonnegative C.total C.unitary_right
  change commonMargin a ≤ nuclearNorm (paddedTarget a s (spectatorSymbol a k) -
    paddedMix s C.weight C.unitary) at hlo
  refine hlo.trans (le_csSup (values_bddAbove a ha ha1 C) ?_)
  exact ⟨Index, inferInstance, inferInstance, paddedDensity s, hX.le, rfl⟩

def attainable (a : ℝ) (k : ℕ) : Set ℝ :=
  { d | ∃ (ι : Type) (hi : Fintype ι) (C : @Competitor k ι hi), distance a C = d }

noncomputable def diamondInf (a : ℝ) (k : ℕ) : ℝ := sInf (attainable a k)

theorem attainable_nonempty (a : ℝ) (k : ℕ) : (attainable a k).Nonempty := by
  let C : Competitor k Unit := ⟨fun _ => 1, fun _ => 1, fun _ => zero_le_one, by simp, by simp⟩
  exact ⟨distance a C, Unit, inferInstance, C, rfl⟩

theorem commonMargin_le_inf (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1) (k : ℕ) :
    commonMargin a ≤ diamondInf a k := by
  refine le_csInf (attainable_nonempty a k) ?_
  rintro _ ⟨ι, hi, C, rfl⟩
  letI := hi
  exact commonMargin_le_distance k a ha ha1 C

theorem below_threshold (noise : ℝ) (h0 : 0 ≤ noise)
    (h : noise < ChannelFinalBridge.noiseThreshold) :
    ∃ c : ℝ, collectiveGap noise < c ∧
      (∀ k, c ≤ diamondInf (1 - noise / 2) k) ∧
      ∀ k (ι : Type) [Fintype ι] (C : Competitor k ι), c ≤ distance (1 - noise / 2) C := by
  let a := 1 - noise / 2
  have ha : tetraSliceQ < a := by
    unfold tetraSliceQ ChannelFinalBridge.noiseThreshold at *
    dsimp [a]
    linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  obtain ⟨_, _, _, hc⟩ := ChannelCompact.tetrahedral_strict_phase_infimum a ha ha1
  have he : collectiveGap noise = 2 * (a - tetraSliceQ) := by
    have hn : 0 ≤ 1 - Real.sqrt 3 / 2 - noise := sub_nonneg.mpr h.le
    rw [collectiveGap, max_eq_right hn]
    unfold a tetraSliceQ
    ring
  exact ⟨commonMargin a, he.symm ▸ hc, commonMargin_le_inf a ha ha1,
    fun k ι _ C => commonMargin_le_distance k a ha ha1 C⟩

private theorem trace_submatrix_equiv {n l : Type*} [Fintype n] [Fintype l]
    (e : l ≃ n) (X : Matrix n n ℂ) : (X.submatrix e e).trace = X.trace :=
  Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem reindex_norm_le {n l : Type*} [Fintype n] [DecidableEq n]
    [Fintype l] [DecidableEq l] (e : l ≃ n) (X : Matrix n n ℂ) :
    nuclearNorm (X.submatrix e e) ≤ nuclearNorm X := by
  apply nuclearNorm_le
  intro Y hY
  let Z := Y.submatrix e.symm e.symm
  have hZ : IsContraction Z := by
    unfold IsContraction at *
    have h := hY.submatrix e.symm
    change ((1 : Matrix l l ℂ).submatrix e.symm e.symm -
      (Yᴴ * Y).submatrix e.symm e.symm).PosSemidef at h
    rw [Matrix.submatrix_one_equiv, ← Matrix.submatrix_mul_equiv _ _ _ e.symm _,
      ← Matrix.conjTranspose_submatrix] at h
    exact h
  have hback : Z.submatrix e e = Y := by
    ext x y
    simp [Z]
  have hpair : tracePair Z X = tracePair Y (X.submatrix e e) := by
    unfold tracePair
    rw [← trace_submatrix_equiv e (Zᴴ * X), ← Matrix.submatrix_mul_equiv Zᴴ X e e e,
      ← Matrix.conjTranspose_submatrix, hback]
  rw [← hpair]
  exact tracePair_le_nuclearNorm hZ

private theorem reindex_norm {n l : Type*} [Fintype n] [DecidableEq n]
    [Fintype l] [DecidableEq l] (e : l ≃ n) (X : Matrix n n ℂ) :
    nuclearNorm (X.submatrix e e) = nuclearNorm X := by
  apply le_antisymm (reindex_norm_le e X)
  have h : (X.submatrix e e).submatrix e.symm e.symm = X := by ext i j; simp
  simpa only [h] using reindex_norm_le e.symm (X.submatrix e e)

private theorem reindex_gap {m' : Type*} [Fintype m'] [DecidableEq m']
    (e : m' ≃ m) (a : ℝ) (C : Competitor k ι) (X : Matrix (System k × m) (System k × m) ℂ) :
    let E := (Equiv.refl (System k)).prodCongr e
    let X' := X.submatrix E E
    (schurWithAncilla (target a k) X - action C X).submatrix E E =
      schurWithAncilla (target a k) X' - action C X' := by
  dsimp only
  let E := (Equiv.refl (System k)).prodCongr e
  have hU (j : ι) : (C.unitary j ⊗ₖ (1 : Matrix m m ℂ)).submatrix E E =
      C.unitary j ⊗ₖ (1 : Matrix m' m' ℂ) := by
    ext x y
    simp [E, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hSchur : (schurWithAncilla (target a k) X).submatrix E E =
      schurWithAncilla (target a k) (X.submatrix E E) := rfl
  have hAction : (action C X).submatrix E E = action C (X.submatrix E E) := by
    change (∑ j, C.weight j • ((C.unitary j ⊗ₖ (1 : Matrix m m ℂ)) * X *
      (C.unitary j ⊗ₖ (1 : Matrix m m ℂ))ᴴ)).submatrix E E = _
    have hterm (j : ι) :
        (((C.unitary j ⊗ₖ (1 : Matrix m m ℂ)) * X *
          (C.unitary j ⊗ₖ (1 : Matrix m m ℂ))ᴴ)).submatrix E E =
        (C.unitary j ⊗ₖ (1 : Matrix m' m' ℂ)) * X.submatrix E E *
          (C.unitary j ⊗ₖ (1 : Matrix m' m' ℂ))ᴴ := by
      rw [← Matrix.submatrix_mul_equiv _ _ E E E, ← Matrix.submatrix_mul_equiv _ _ E E E,
        ← Matrix.conjTranspose_submatrix, hU]
    ext x y
    simp only [action, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (fun M : Matrix (System k × m') (System k × m') ℂ => C.weight j • M x y)
        (hterm j)
  change (schurWithAncilla (target a k) X).submatrix E E - (action C X).submatrix E E = _
  rw [hSchur, hAction]

/-- Standard-basis version of the same variational set. -/
def finValues (a : ℝ) (C : Competitor k ι) : Set ℝ :=
  { e | ∃ (m : ℕ) (X : Matrix (System k × Fin m) (System k × Fin m) ℂ),
    nuclearNorm X ≤ 1 ∧ nuclearNorm (schurWithAncilla (target a k) X - action C X) = e }

theorem finValues_eq_values (a : ℝ) (C : Competitor k ι) :
    finValues a C = values a C := by
  ext y
  constructor
  · rintro ⟨m, X, h, rfl⟩
    exact ⟨Fin m, inferInstance, inferInstance, X, h, rfl⟩
  · rintro ⟨m, hm, dm, X, h, rfl⟩
    letI := hm
    letI := dm
    let e := (Fintype.equivFin m).symm
    let E := (Equiv.refl (System k)).prodCongr e
    refine ⟨Fintype.card m, X.submatrix E E, (reindex_norm E X).trans_le h, ?_⟩
    rw [← reindex_gap e a C X]
    exact reindex_norm E _

theorem distance_eq_fin_sup (a : ℝ) (C : Competitor k ι) :
    distance a C = sSup (finValues a C) := by
  rw [distance, finValues_eq_values]

#print axioms finValues_eq_values
#print axioms values_bddAbove
#print axioms commonMargin_le_inf
#print axioms below_threshold

end PaddedDiamond
