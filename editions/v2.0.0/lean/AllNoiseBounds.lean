import ChannelEffects
import FixedMarginal.CollectiveDistance

open Matrix
open scoped Matrix Kronecker BigOperators ComplexOrder

namespace ChannelAllNoise

open FixedMarginal FixedMarginal.SaturatedChannelBridge FixedMarginal.TraceDual
open ChannelEffects (Choi Space)

private theorem embedding_isometry {α : Type*} [Fintype α] [DecidableEq α] :
    (thirdUseEmbedding : Matrix (α × α) α ℂ)ᴴ * (thirdUseEmbedding : Matrix (α × α) α ℂ) = (1 : Matrix α α ℂ) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, thirdUseEmbedding,
    Matrix.one_apply, Prod.mk.injEq, eq_comm]

private theorem lift_mul (P Q : CubeMatrix) :
    thirdUseLift P * thirdUseLift Q = thirdUseLift (P * Q) := by
  unfold thirdUseLift
  calc
    _ = thirdUseEmbedding * (P * ((thirdUseEmbedding : Matrix Space Index ℂ)ᴴ *
        thirdUseEmbedding) * Q) * thirdUseEmbeddingᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [embedding_isometry, Matrix.mul_one]

private theorem lift_trace (P : CubeMatrix) : (thirdUseLift P).trace = P.trace := by
  rw [thirdUseLift, Matrix.trace_mul_comm, ← Matrix.mul_assoc, embedding_isometry, Matrix.one_mul]

private theorem lift_herm (P : CubeMatrix) (h : Pᴴ = P) : (thirdUseLift P)ᴴ = thirdUseLift P := by
  simp [thirdUseLift, Matrix.conjTranspose_mul, Matrix.mul_assoc, h]

private theorem lift_unitary_probability (P U : CubeMatrix) :
    let d := fun i => U i i
    ((thirdUseLift P * thirdUseUnitaryOutput U).trace).re =
      (star d ⬝ᵥ P *ᵥ d).re / 64 := by
  dsimp only
  let A := U ⊗ₖ (1 : CubeMatrix)
  let ψ := A *ᵥ thirdUseInput
  have hvector (x : Space) : ψ x = U x.1 x.2 / 8 := by
    rcases x with ⟨a, b⟩
    change (_ *ᵥ _) _ = _
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp [A, thirdUseInput, Matrix.one_apply, div_eq_mul_inv]
  have hcompress : (thirdUseEmbedding : Matrix Space Index ℂ)ᴴ *ᵥ ψ =
      (1 / 8 : ℂ) • (fun i => U i i) := by
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, thirdUseEmbedding,
      hvector, Finset.sum_ite_eq', div_eq_mul_inv, mul_comm]
  have houtput : thirdUseUnitaryOutput U = vecMulVec ψ (star ψ) := by
    change A * vecMulVec thirdUseInput (star thirdUseInput) * Aᴴ = _
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  rw [houtput, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [thirdUseLift, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hstar := Matrix.star_mulVec (thirdUseEmbedding : Matrix Space Index ℂ)ᴴ ψ
  rw [Matrix.conjTranspose_conjTranspose] at hstar
  rw [← hstar, hcompress, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
  simp
  ring

private theorem lift_apply (M : CubeMatrix) (x y : Space) :
    thirdUseLift M x y = if x.1 = x.2 ∧ y.1 = y.2 then M x.1 y.1 else 0 := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  by_cases hab : a = b <;> by_cases hcd : c = d
  · subst b
    subst d
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · have hy (i : Index) : ¬ (c = i ∧ d = i) := fun h => hcd (h.1.trans h.2.symm)
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, hy, hcd]
  · have hx (i : Index) : ¬ (a = i ∧ b = i) := fun h => hab (h.1.trans h.2.symm)
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, hx, hab]
  · have hy (i : Index) : ¬ (c = i ∧ d = i) := fun h => hcd (h.1.trans h.2.symm)
    simp [thirdUseLift, thirdUseEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, hy, hab]

noncomputable def q : ℝ := (2 + Real.sqrt 3) / 4

noncomputable def symbol (noise : ℝ) : CubeMatrix :=
  radialSymbol (1 - noise) ⊗ₖ (radialSymbol (1 - noise) ⊗ₖ radialSymbol (1 - noise))

noncomputable def action {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (p : ι → ℝ) (U : ι → CubeMatrix) (X : Matrix (Index × m) (Index × m) ℂ) :
    Matrix (Index × m) (Index × m) ℂ :=
  ∑ j, (p j : ℂ) • ((U j ⊗ₖ (1 : Matrix m m ℂ)) * X * (U j ⊗ₖ (1 : Matrix m m ℂ))ᴴ)

noncomputable def choiGap {ι : Type*} [Fintype ι]
    (noise : ℝ) (p : ι → ℝ) (U : ι → CubeMatrix) : ℝ :=
  nuclearNorm (schurWithAncilla (symbol noise) thirdUseDensity - action p U thirdUseDensity)

private theorem schur_at_choi (M : CubeMatrix) :
    schurWithAncilla M thirdUseDensity = thirdUseLift ((1 / 64 : ℂ) • M) := by
  ext x y
  rw [lift_apply]
  by_cases hx : x.1 = x.2 <;> by_cases hy : y.1 = y.2 <;>
    simp [schurWithAncilla, thirdUseDensity, thirdUseInput, hx, hy, Matrix.vecMulVec_apply,
      Matrix.smul_apply, smul_eq_mul, star_ofNat]; ring

private theorem symbol_diag (noise : ℝ) (i : Index) : symbol noise i i = 1 := by
  simp [symbol, Matrix.kroneckerMap_apply, radialSymbol, tetraH_diag]

private theorem target_trace (noise : ℝ) :
    (schurWithAncilla (symbol noise) thirdUseDensity : Choi).trace = 1 := by
  rw [schur_at_choi, lift_trace, Matrix.trace_smul]
  norm_num [Matrix.trace, symbol_diag, Fintype.card_prod]

private theorem local_P_trace (noise : ℝ) :
    (tetraP * radialSymbol (1 - noise)).trace = 4 * (1 - (noise : ℂ) / 2) := by
  have he : tetraH = tetraP + tetraP - 1 := by
    ext i j
    simp [tetraP, tetraGram, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply]
    ring
  simp [radialSymbol, he, mul_add, mul_sub, tetraP_sq, Matrix.trace_add, Matrix.trace_smul,
    tetraP_trace]
  ring

private theorem local_trace (noise : ℝ) : (radialSymbol (1 - noise)).trace = 4 := by
  simp [Matrix.trace, radialSymbol, tetraH_diag]

private noncomputable def ppp : CubeMatrix := tetraP ⊗ₖ (tetraP ⊗ₖ tetraP)
private noncomputable def pII : CubeMatrix := tetraP ⊗ₖ (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)

private theorem ppp_target (noise : ℝ) :
    ChannelEffects.born (thirdUseLift ppp) (schurWithAncilla (symbol noise) thirdUseDensity) =
      (1 - noise / 2)^3 := by
  rw [ChannelEffects.born, schur_at_choi, lift_mul, lift_trace, Matrix.mul_smul, Matrix.trace_smul]
  simp only [ppp, symbol, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, local_P_trace]
  have he : (1 : ℂ) - (noise : ℂ) / 2 = ((1 - noise / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [he]
  simp [Complex.mul_re, pow_succ]
  ring

private theorem pII_target (noise : ℝ) :
    ChannelEffects.born (thirdUseLift pII) (schurWithAncilla (symbol noise) thirdUseDensity) =
      1 - noise / 2 := by
  have hid : (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) =
      (1 : FourMatrix) ⊗ₖ (1 : FourMatrix) := by simp
  rw [ChannelEffects.born, schur_at_choi, lift_mul, lift_trace, Matrix.mul_smul, Matrix.trace_smul]
  simp only [pII, hid, symbol, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.trace_kronecker, local_P_trace, local_trace]
  simp [Complex.mul_re]
  ring

private theorem pII_cap (d : Index → ℂ) (hd : ∀ i, ‖d i‖ ≤ 1) :
    (star d ⬝ᵥ pII *ᵥ d).re / 64 ≤ q := by
  rw [pII, tetraSliceScore_average_eq_lifted]
  have h (j k : Fin 4) : tetraSliceScore (fun i => d (i,j,k)) ≤ q := by
    have h := tetraW_polydisc_normSq_le (fun i => d (i,j,k)) (fun i => hd (i,j,k))
    unfold tetraSliceScore q
    linarith only [h]
  have hsum : (∑ j, ∑ k, tetraSliceScore (fun i => d (i,j,k))) ≤
      ∑ _j : Fin 4, ∑ _k : Fin 4, q :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => h j k
  simp at hsum
  linarith only [hsum]

private def assocIndex : ThirdUseSystem ≃ Index := Equiv.prodAssoc _ _ _

/-- Transport the baseline Gram bound through the product-index association. -/
private theorem ppp_cap (b : ℝ)
    (hframe : ∀ ψ : ThirdUseLatent → ℂ, (∑ i, Complex.normSq (ψ i)) = 1 →
      (∑ i, ‖(thirdUseFrame *ᵥ ψ) i‖) ≤ 8 * Real.sqrt q * b)
    (d : Index → ℂ) (hd : ∀ i, ‖d i‖ ≤ 1) :
    (star d ⬝ᵥ ppp *ᵥ d).re / 64 ≤ q * b^2 := by
  let z := d ∘ assocIndex
  have hact (i : ThirdUseSystem) :
      (ppp *ᵥ d) (assocIndex i) =
        (((tetraP ⊗ₖ tetraP) ⊗ₖ tetraP) *ᵥ z) i := by
    unfold Matrix.mulVec dotProduct
    symm
    apply Fintype.sum_equiv assocIndex
    rintro ⟨⟨a,b⟩,c⟩
    rcases i with ⟨⟨i,j⟩,k⟩
    simp [ppp, z, assocIndex, Matrix.kroneckerMap_apply, mul_assoc]
  have hquad :
      star z ⬝ᵥ ((tetraP ⊗ₖ tetraP) ⊗ₖ tetraP) *ᵥ z = star d ⬝ᵥ ppp *ᵥ d := by
    unfold dotProduct
    apply Fintype.sum_equiv assocIndex
    intro i
    rw [← hact]
    rfl
  have h := productFrame_polydisc_gram_le thirdUseFrame (8 * Real.sqrt q * b)
    hframe z (fun i => hd (assocIndex i))
  rw [thirdUseFrame_projection, hquad, mul_pow, mul_pow, Real.sq_sqrt (by unfold q; positivity)] at h
  linarith only [h]

private theorem binary_lower {ι : Type*} [Fintype ι] (noise : ℝ) (p : ι → ℝ)
    (U : ι → CubeMatrix) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hU : ∀ i, U i * (U i)ᴴ = 1) (P : CubeMatrix) (hP : Pᴴ = P) (hPP : P*P=P)
    (target cap : ℝ)
    (ht : ChannelEffects.born (thirdUseLift P) (schurWithAncilla (symbol noise) thirdUseDensity) = target)
    (hc : ∀ d : Index → ℂ, (∀ i, ‖d i‖ ≤ 1) → (star d ⬝ᵥ P *ᵥ d).re / 64 ≤ cap) :
    2 * (target - cap) ≤ choiGap noise p U := by
  let X : Choi := schurWithAncilla (symbol noise) thirdUseDensity - action p U thirdUseDensity
  have htr : X.trace = 0 := by
    change (_ - ∑ j, (p j : ℂ) • thirdUseUnitaryOutput (U j)).trace = 0
    simp [Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul, target_trace,
      ChannelEffects.choi_unitary_trace _ (hU _), ← Complex.ofReal_sum, hs]
  have hw := traceNuclear_binary_witness (thirdUseLift P) X (lift_herm _ hP)
    (by rw [lift_mul, hPP]) htr
  have hmix : ∑ j, p j * ChannelEffects.born (thirdUseLift P) (thirdUseUnitaryOutput (U j)) ≤ cap := by
    calc
      _ ≤ ∑ j, p j * cap := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (hp j)
        rw [ChannelEffects.born, lift_unitary_probability]
        exact hc _ (unitary_diagonal_norm_le_one _ (hU j))
      _ = cap := by rw [← Finset.sum_mul, hs, one_mul]
  have he : ((thirdUseLift P) * X).trace.re =
      target - ∑ j, p j * ChannelEffects.born (thirdUseLift P) (thirdUseUnitaryOutput (U j)) := by
    change ChannelEffects.born (thirdUseLift P)
      (schurWithAncilla (symbol noise) thirdUseDensity - ∑ j, p j • thirdUseUnitaryOutput (U j)) = _
    have hsub (A B : Choi) : ChannelEffects.born (thirdUseLift P) (A - B) =
        ChannelEffects.born (thirdUseLift P) A - ChannelEffects.born (thirdUseLift P) B := by
      simp [ChannelEffects.born, Matrix.mul_sub, Matrix.trace_sub]
    rw [hsub, ht, ChannelEffects.born_mixture]
  change 2 * (target - cap) ≤ nuclearNorm X
  rw [he] at hw
  linarith only [hw, hmix]

/-- Both constants also bound the flat-phase maximization defining q₃. -/
theorem flat_phase_bounds (d : Index → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    (star d ⬝ᵥ ppp *ᵥ d).re / 64 ≤ q * (161 / 162 : ℝ)^2 ∧
    (star d ⬝ᵥ ppp *ᵥ d).re / 64 ≤ q * thirdUseSharpAffinity^2 := by
  exact ⟨ppp_cap _ thirdUseFrame_l1_bound d (fun i => (hd i).le),
    ppp_cap _ thirdUseFrame_sharp_l1_bound d (fun i => (hd i).le)⟩

/-- The set of flat-phase acceptance probabilities of the triple projector. -/
noncomputable def flatPhaseScores : Set ℝ :=
  (fun d : Index → ℂ => (star d ⬝ᵥ ppp *ᵥ d).re / 64) ''
    (Set.univ.pi fun _ => Metric.sphere (0 : ℂ) 1)

/-- The flat-phase supremum is attained and obeys both affinity bounds. -/
theorem q3_attains_and_is_bounded :
    IsGreatest flatPhaseScores (sSup flatPhaseScores) ∧
      sSup flatPhaseScores ≤ q * (161 / 162 : ℝ)^2 ∧
      sSup flatPhaseScores ≤ q * thirdUseSharpAffinity^2 ∧ sSup flatPhaseScores < q := by
  let S : Set (Index → ℂ) := Set.univ.pi fun _ => Metric.sphere (0 : ℂ) 1
  let f : (Index → ℂ) → ℝ := fun d => (star d ⬝ᵥ ppp *ᵥ d).re / 64
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_sphere _ _
  have hne : S.Nonempty := ⟨fun _ => 1, Set.mem_univ_pi.mpr fun _ => by simp⟩
  have hf : Continuous f := by
    have he : f = fun d => (∑ i, ∑ j, starRingEnd ℂ (d i) * (ppp i j * d j)).re / 64 := by
      funext d
      simp [f, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [he]
    exact (Complex.continuous_re.comp (continuous_finset_sum _ fun i _ =>
      continuous_finset_sum _ fun j _ =>
        (Complex.continuous_conj.comp (continuous_apply i)).mul
          (continuous_const.mul (continuous_apply j)))).div_const _
  obtain ⟨d, hd, hmax⟩ := hS.exists_isMaxOn hne hf.continuousOn
  have hgreat : IsGreatest flatPhaseScores (f d) := by
    refine ⟨⟨d, hd, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hmax hz
  have hd' (i : Index) : ‖d i‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using Set.mem_univ_pi.mp hd i
  obtain ⟨h₁, h₂⟩ := flat_phase_bounds d hd'
  have hq : 0 < q := by unfold q; positivity
  have hlt : q * (161 / 162 : ℝ)^2 < q := by nlinarith only [hq]
  rw [hgreat.csSup_eq]
  exact ⟨hgreat, h₁, h₂, h₁.trans_lt hlt⟩

/-- The single-site and triple-projector witnesses use the same normalized
maximally entangled input, and apply to every finite arbitrary-unitary mixture. -/
theorem three_use_choi_bounds {ι : Type*} [Fintype ι] (noise : ℝ) (p : ι → ℝ)
    (U : ι → CubeMatrix) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hU : ∀ i, U i * (U i)ᴴ = 1) :
    nuclearNorm (thirdUseDensity : Choi) = 1 ∧
    max (collectiveGap noise)
      (2 * ((1 - noise / 2)^3 - q * (161 / 162 : ℝ)^2)) ≤ choiGap noise p U ∧
    max (collectiveGap noise)
      (2 * ((1 - noise / 2)^3 - q * thirdUseSharpAffinity^2)) ≤ choiGap noise p U := by
  have hP : pppᴴ = ppp := by simp [ppp, Matrix.conjTranspose_kronecker, tetraP_herm]
  have hPP : ppp * ppp = ppp := by simp [ppp, ← Matrix.mul_kronecker_mul, tetraP_sq]
  have hM : pIIᴴ = pII := by simp [pII, Matrix.conjTranspose_kronecker, tetraP_herm]
  have hMM : pII * pII = pII := by simp [pII, ← Matrix.mul_kronecker_mul, tetraP_sq]
  have hm := binary_lower noise p U hp hs hU pII hM hMM _ _ (pII_target noise) pII_cap
  have hr : 1 - Real.sqrt 3 / 2 - noise = 2 * (1 - noise / 2 - q) := by unfold q; ring
  have hrad : collectiveGap noise ≤ choiGap noise p U := by
    rw [collectiveGap, hr]
    exact max_le (nuclearNorm_nonneg _) hm
  have hp1 := binary_lower noise p U hp hs hU ppp hP hPP _ _ (ppp_target noise)
    (ppp_cap _ thirdUseFrame_l1_bound)
  have hp2 := binary_lower noise p U hp hs hU ppp hP hPP _ _ (ppp_target noise)
    (ppp_cap _ thirdUseFrame_sharp_l1_bound)
  exact ⟨thirdUseDensity_nuclearNorm (by norm_num [Index, Fintype.card_prod]),
    max_le hrad hp1, max_le hrad hp2⟩

/-- Both lower bounds apply to every candidate operational diamond upper bound.
The test input has an explicit 64-dimensional ancilla and unhalved norm one. -/
theorem three_use_diamond_lower {ι : Type*} [Fintype ι] (noise : ℝ) (p : ι → ℝ)
    (U : ι → CubeMatrix) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hU : ∀ i, U i * (U i)ᴴ = 1) (B : ℝ)
    (hB : ∀ (m : Type) [Fintype m] [DecidableEq m]
      (X : Matrix (Index × m) (Index × m) ℂ), nuclearNorm X ≤ 1 →
      nuclearNorm (schurWithAncilla (symbol noise) X - action p U X) ≤ B) :
    max (collectiveGap noise) (2 * ((1 - noise / 2)^3 - q * (161 / 162 : ℝ)^2)) ≤ B ∧
    max (collectiveGap noise) (2 * ((1 - noise / 2)^3 - q * thirdUseSharpAffinity^2)) ≤ B := by
  obtain ⟨hX, h₁, h₂⟩ := three_use_choi_bounds noise p U hp hs hU
  have hgap : choiGap noise p U ≤ B := hB Index thirdUseDensity hX.le
  exact ⟨h₁.trans hgap, h₂.trans hgap⟩

/-- The manuscript's sufficient linear window, before taking the positive part
of the two-use branch. The exact crossover instead solves the cubic equality. -/
theorem cubic_strict_above_radial (noise b : ℝ) (h₀ : 0 ≤ noise) (h₁ : noise ≤ 1)
    (hcut : noise < q * (1 - b^2)) :
    1 - Real.sqrt 3 / 2 - noise <
      2 * ((1 - noise / 2)^3 - q * b^2) := by
  have ha : 0 ≤ 1 - noise / 2 := by linarith
  have hb : 0 ≤ 1 - noise / 4 := by linarith
  have hprod : (1 - noise / 2) * (1 - noise / 4) ≤ 1 :=
    mul_le_one₀ (by linarith) hb (by linarith)
  have h := mul_le_mul_of_nonneg_left hprod h₀
  have hid : (1 - noise / 2) - (1 - noise / 2)^3 =
      noise * ((1 - noise / 2) * (1 - noise / 4)) := by ring
  have he : 1 - Real.sqrt 3 / 2 - noise = 2 * (1 - noise / 2 - q) := by unfold q; ring
  rw [he]
  linarith only [hcut, h, hid]

private theorem sharp_affinity_ge : (15 / 16 : ℝ) ≤ thirdUseSharpAffinity := by
  have hhigh : (1 / 16 : ℝ) ≤ thirdUseSharpHigh := by
    unfold thirdUseSharpHigh
    linarith [Real.sqrt_nonneg (5 / 3 : ℝ)]
  have hhigh' : thirdUseSharpHigh ≤ 1 / 6 := by
    have hs : Real.sqrt (5 / 3 : ℝ) ≤ 5 / 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 3),
        Real.sqrt_nonneg (5 / 3 : ℝ)]
    unfold thirdUseSharpHigh
    linarith
  have hlow : (7 / 30 : ℝ)^2 ≤ thirdUseSharpLow := by
    unfold thirdUseSharpLow
    linarith
  have h₁ := Real.sqrt_le_sqrt hhigh
  have h₂ := Real.sqrt_le_sqrt hlow
  have h₁' : (1 / 4 : ℝ) ≤ Real.sqrt thirdUseSharpHigh := by
    convert h₁ using 1
    rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 30)] at h₂
  unfold thirdUseSharpAffinity
  linarith

private theorem cubic_strict_above_collective_of_affinity (noise b : ℝ)
    (h₀ : 0 ≤ noise) (h₁ : noise ≤ 1) (hb : 15 / 16 ≤ b)
    (hcut : noise < q * (1 - b^2)) :
    collectiveGap noise < 2 * ((1 - noise / 2)^3 - q * b^2) := by
  have hq : 0 ≤ q := by unfold q; positivity
  have hs : Real.sqrt (3 : ℝ) < 7 / 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  have hq₁ : q ≤ 1 := by unfold q; linarith
  have hbsq : (15 / 16 : ℝ)^2 ≤ b^2 := by
    exact pow_le_pow_left₀ (by norm_num) hb _
  have hcutbound : q * (1 - b^2) ≤ 1 / 8 := by
    calc
      _ ≤ q * (1 - (15 / 16 : ℝ)^2) := by gcongr
      _ ≤ 1 * (1 - (15 / 16 : ℝ)^2) := by gcongr
      _ ≤ _ := by norm_num
  have hrad : 0 ≤ 1 - Real.sqrt 3 / 2 - noise := by
    linarith [hcut.trans_le hcutbound]
  rw [collectiveGap, max_eq_right hrad]
  exact cubic_strict_above_radial noise b h₀ h₁ hcut

theorem original_strict_window (noise : ℝ) (h₀ : 0 ≤ noise) (h₁ : noise ≤ 1)
    (hcut : noise < q * (1 - (161 / 162 : ℝ)^2)) :
    collectiveGap noise < 2 * ((1 - noise / 2)^3 - q * (161 / 162 : ℝ)^2) :=
  cubic_strict_above_collective_of_affinity noise _ h₀ h₁ (by norm_num) hcut

theorem sharp_strict_window (noise : ℝ) (h₀ : 0 ≤ noise) (h₁ : noise ≤ 1)
    (hcut : noise < q * (1 - thirdUseSharpAffinity^2)) :
    collectiveGap noise < 2 * ((1 - noise / 2)^3 - q * thirdUseSharpAffinity^2) :=
  cubic_strict_above_collective_of_affinity noise _ h₀ h₁ sharp_affinity_ge hcut

#print axioms original_strict_window
#print axioms sharp_strict_window
#print axioms q3_attains_and_is_bounded
#print axioms three_use_choi_bounds
#print axioms three_use_diamond_lower
#print axioms cubic_strict_above_radial

end ChannelAllNoise
