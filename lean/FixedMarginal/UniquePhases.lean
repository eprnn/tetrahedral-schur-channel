import FixedMarginal.FrameBound
import FixedMarginal.Threshold

open scoped BigOperators Matrix ComplexConjugate

namespace FixedMarginal

private noncomputable def a : ℝ := Real.sqrt (1 / 6)
private noncomputable def b : ℝ := Real.sqrt (1 / 2)

private theorem a_pos : 0 < a := Real.sqrt_pos.2 (by norm_num)
private theorem b_nonneg : 0 ≤ b := Real.sqrt_nonneg _
private theorem a_sq : a ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
private theorem b_sq : b ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)

private noncomputable def gap (p : ℝ) : ℝ :=
  (Real.sqrt p - a) ^ 2 * (b - Real.sqrt p) * (Real.sqrt p + b + 2 * a)

private theorem gap_nonneg (p : ℝ) (hp : p ≤ 1 / 2) : 0 ≤ gap p := by
  have hy : Real.sqrt p ≤ b := Real.sqrt_le_sqrt hp
  have ha := a_pos
  have hb := b_nonneg
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hy)) (by positivity)

private theorem gap_eq_zero_nodes (p : ℝ) (hp : 0 ≤ p) (hg : gap p = 0) :
    p = 1 / 6 ∨ p = 1 / 2 := by
  have hpos : 0 < Real.sqrt p + b + 2 * a := by
    have ha := a_pos
    have hb := b_nonneg
    positivity
  have hzero : (Real.sqrt p - a) ^ 2 * (b - Real.sqrt p) = 0 :=
    (mul_eq_zero.mp hg).resolve_right hpos.ne'
  rcases mul_eq_zero.mp hzero with h | h
  · have he : Real.sqrt p = a := sub_eq_zero.mp (pow_eq_zero h)
    left
    rw [← Real.sq_sqrt hp, he, a_sq]
  · have he : Real.sqrt p = b := (sub_eq_zero.mp h).symm
    right
    rw [← Real.sq_sqrt hp, he, b_sq]

private theorem gap_expanded (p : ℝ) (hp : 0 ≤ p) :
    gap p = -p ^ 2 + (b ^ 2 + 2 * a * b + 3 * a ^ 2) * p +
      a ^ 2 * (b ^ 2 + 2 * a * b) - (2 * a * (a + b) ^ 2) * Real.sqrt p := by
  unfold gap
  generalize he : Real.sqrt p = y
  have hy : y ^ 2 = p := by rw [← he, Real.sq_sqrt hp]
  rw [← hy]
  ring

private theorem gap_sum (p : Fin 4 → ℝ) (hn : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hq : ∑ i, p i ^ 2 = 1 / 3) :
    (∑ i, gap (p i)) = (2 * a * (a + b) ^ 2) * (b + 3 * a - ∑ i, Real.sqrt (p i)) := by
  simp_rw [gap_expanded _ (hn _)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, hq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have heq : -((1 / 3 : ℝ)) + (b ^ 2 + 2 * a * b + 3 * a ^ 2) * 1 +
      4 * (a ^ 2 * (b ^ 2 + 2 * a * b)) =
      (2 * a * (a + b) ^ 2) * (b + 3 * a) := by
    have h1 : gap (1 / 2) = 0 := by simp [gap, b]
    have h2 : gap (1 / 6) = 0 := by simp [gap, a]
    have e1 := gap_expanded (1 / 2) (by norm_num)
    have e2 := gap_expanded (1 / 6) (by norm_num)
    change gap (1 / 2) = _ - _ * b at e1
    change gap (1 / 6) = _ - _ * a at e2
    rw [h1] at e1
    rw [h2] at e2
    linear_combination -e1 - 3 * e2
  rw [← Finset.mul_sum]
  linear_combination heq

/-- Equality in the tetrahedral square-root sum occurs exactly at a
permutation of one population 1/2 and three populations 1/6. -/
theorem tetrahedral_sqrt_sum_eq_iff (p : Fin 4 → ℝ)
    (h : ∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2)
    (hs : ∑ i, p i = 1) (hq : ∑ i, p i ^ 2 = 1 / 3) :
    (∑ i, Real.sqrt (p i)) = Real.sqrt (2 + Real.sqrt 3) ↔
      ∃ j : Fin 4, ∀ i, p i = if i = j then 1 / 2 else 1 / 6 := by
  constructor
  · intro he
    have hsum := gap_sum p (fun i => (h i).1) hs hq
    rw [he, ← tetrahedral_sqrt_sum_attainment] at hsum
    change (∑ i, gap (p i)) = _ * (b + 3 * a - (b + 3 * a)) at hsum
    rw [sub_self, mul_zero] at hsum
    have hnodes (i : Fin 4) : p i = 1 / 6 ∨ p i = 1 / 2 := by
      have hpos (j : Fin 4) : 0 ≤ gap (p j) := gap_nonneg _ (h j).2
      have hle : gap (p i) ≤ ∑ j, gap (p j) :=
        Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
      rw [hsum] at hle
      exact gap_eq_zero_nodes _ (h i).1 (le_antisymm hle (hpos i))
    have hex : ∃ j, p j = 1 / 2 := by
      by_contra! hn
      have ha (i : Fin 4) : p i = 1 / 6 := (hnodes i).resolve_right (hn i)
      simp [ha] at hs
      norm_num at hs
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, fun i => ?_⟩
    by_cases hij : i = j
    · simpa [hij] using hj
    · have hni : p i ≠ 1 / 2 := by
        intro hi
        have hall (k : Fin 4) : 0 ≤ p k - 1 / 6 := by
          rcases hnodes k with hk | hk <;> rw [hk] <;> norm_num
        have hpair : (∑ k ∈ ({i, j} : Finset (Fin 4)), (p k - 1 / 6)) ≤
            ∑ k, (p k - 1 / 6) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hall k)
        simp [hi, hj, hij, Finset.sum_sub_distrib, hs] at hpair
        norm_num at hpair
      simpa [hij] using (hnodes i).resolve_right hni
  · rintro ⟨j, hj⟩
    rw [← tetrahedral_sqrt_sum_attainment]
    change _ = b + 3 * a
    have ht (i : Fin 4) : Real.sqrt (p i) = a + (if i = j then b - a else 0) := by
      rw [hj]
      by_cases he : i = j
      · simp only [if_pos he]
        change b = a + (b - a)
        ring
      · simp only [if_neg he, add_zero]
        rfl
    simp_rw [ht]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring

private theorem normed_dual (W : Matrix (Fin 4) (Fin 2) ℂ) (z : Fin 4 → ℂ)
    (q : ℝ) (hq : 0 < q) (he : (∑ j, Complex.normSq ((Wᴴ *ᵥ z) j)) = q) :
    ∃ ψ : Fin 2 → ℂ, (∑ j, Complex.normSq (ψ j)) = 1 ∧
      star z ⬝ᵥ (W *ᵥ ψ) = (Real.sqrt q : ℂ) := by
  let g : Fin 2 → ℂ := Wᴴ *ᵥ z
  let s : ℝ := Real.sqrt q
  have hs : 0 < s := Real.sqrt_pos.2 hq
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsSq : s ^ 2 = q := Real.sq_sqrt hq.le
  have hsNormSq : Complex.normSq (s : ℂ) = q := by
    rw [Complex.normSq_ofReal, ← pow_two, hsSq]
  let ψ (j : Fin 2) : ℂ := g j / (s : ℂ)
  refine ⟨ψ, ?_, ?_⟩
  · simp only [ψ, Complex.normSq_div, hsNormSq]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    change (∑ j, Complex.normSq ((Wᴴ *ᵥ z) j)) * q⁻¹ = 1
    rw [he, mul_inv_cancel₀ hq.ne']
  · change star z ⬝ᵥ (W *ᵥ ψ) = (s : ℂ)
    rw [Matrix.dotProduct_mulVec]
    have adjoint : star z ᵥ* W = star g := by
      simpa [g] using (Matrix.star_mulVec Wᴴ z).symm
    rw [adjoint]
    calc
      star g ⬝ᵥ ψ = (∑ j, (Complex.normSq (g j) : ℂ)) / (s : ℂ) := by
        rw [dotProduct, div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        simp only [ψ, Pi.star_apply, div_eq_mul_inv, ← mul_assoc]
        rw [mul_comm (star (g j)) (g j), ← Complex.mul_conj]
        rfl
      _ = (q : ℂ) / (s : ℂ) := by
        rw [← Complex.ofReal_sum, show (∑ j, Complex.normSq (g j)) = q from he]
      _ = (s : ℂ) := by
        apply (div_eq_iff hsC).2
        have hmul : q = s * s := by rw [← sq, hsSq]
        exact_mod_cast hmul

private theorem eq_of_re_eq_norm (w : ℂ) (h : w.re = ‖w‖) : w = (‖w‖ : ℂ) := by
  have hs : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hi : w.im = 0 := by rw [← h] at hs; nlinarith
  apply Complex.ext <;> simp [h, hi]

/-- A maximizing phase vector aligns coordinate by coordinate with a
normalized frame output of tetrahedral-ray populations. -/
theorem tetraW_phase_maximizer_alignment (z : Fin 4 → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hmax : (∑ j, Complex.normSq ((tetraWᴴ *ᵥ z) j)) = 2 + Real.sqrt 3) :
    ∃ (ψ : Fin 2 → ℂ) (j : Fin 4),
      (∑ k, Complex.normSq (ψ k)) = 1 ∧
      (∀ i, tetraPopulation ψ i = if i = j then 1 / 2 else 1 / 6) ∧
      ∀ i, (tetraW *ᵥ ψ) i = (‖(tetraW *ᵥ ψ) i‖ : ℂ) * z i := by
  obtain ⟨ψ, hψ, hd⟩ := normed_dual tetraW z _ (by positivity) hmax
  let w : Fin 4 → ℂ := tetraW *ᵥ ψ
  have hsum : (∑ i, (star (z i) * w i).re) = Real.sqrt (2 + Real.sqrt 3) := by
    have he := congrArg Complex.re hd
    simpa [dotProduct, Pi.star_apply, Complex.re_sum, w] using he
  have hnorm (i : Fin 4) : ‖star (z i) * w i‖ = ‖w i‖ := by simp [hz]
  have hle (i : Fin 4) : (star (z i) * w i).re ≤ ‖w i‖ :=
    (Complex.re_le_norm _).trans_eq (hnorm i)
  have hp (i : Fin 4) : 0 ≤ tetraPopulation ψ i ∧ tetraPopulation ψ i ≤ 1 / 2 :=
    ⟨Complex.normSq_nonneg _, tetraPopulation_le_half ψ hψ i⟩
  have hp₁ := tetraPopulation_sum ψ hψ
  have hp₂ := tetraPopulation_sum_sq ψ hψ
  have hupper : (∑ i, ‖w i‖) ≤ Real.sqrt (2 + Real.sqrt 3) := by
    simp only [Complex.norm_def, Fin.sum_univ_four]
    exact tetrahedral_sqrt_sum_le _ _ _ _ (hp 0) (hp 1) (hp 2) (hp 3)
      (by simpa only [Fin.sum_univ_four] using hp₁)
      (by simpa only [Fin.sum_univ_four] using hp₂)
  have he : (∑ i, ‖w i‖) = Real.sqrt (2 + Real.sqrt 3) :=
    le_antisymm hupper (hsum ▸ Finset.sum_le_sum fun i _ => hle i)
  obtain ⟨j, hj⟩ := (tetrahedral_sqrt_sum_eq_iff (tetraPopulation ψ) hp hp₁ hp₂).mp he
  refine ⟨ψ, j, hψ, hj, fun i => ?_⟩
  have hzero : (∑ k, (‖w k‖ - (star (z k) * w k).re)) = 0 := by
    rw [Finset.sum_sub_distrib, he, hsum, sub_self]
  have hsingle : ‖w i‖ - (star (z i) * w i).re ≤
      ∑ k, (‖w k‖ - (star (z k) * w k).re) :=
    Finset.single_le_sum (fun k _ => sub_nonneg.mpr (hle k)) (Finset.mem_univ i)
  rw [hzero] at hsingle
  have hre : (star (z i) * w i).re = ‖star (z i) * w i‖ := by
    rw [hnorm i]
    exact le_antisymm (hle i) (sub_nonpos.mp hsingle)
  have hw := eq_of_re_eq_norm _ hre
  rw [hnorm i] at hw
  have hsquared : (Complex.normSq (z i) : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz i]
    norm_num
  change w i = _
  calc
    w i = z i * (star (z i) * w i) := by
      rw [← mul_assoc]
      change w i = (z i * conj (z i)) * w i
      rw [Complex.mul_conj, hsquared, one_mul]
    _ = _ := by rw [hw, mul_comm]

private theorem row_aligned (ψ : Fin 2 → ℂ) (j : Fin 4)
    (hψ : (∑ k, Complex.normSq (ψ k)) = 1)
    (hj : tetraPopulation ψ j = 1 / 2) :
    ∀ k, ψ k = (2 * (tetraW *ᵥ ψ) j) * conj (tetraW j k) := by
  let w := (tetraW *ᵥ ψ) j
  let α := 2 * w
  have hw : Complex.normSq w = 1 / 2 := hj
  have hα : Complex.normSq α = 2 := by
    rw [show α = 2 * w from rfl, Complex.normSq_mul, hw]
    norm_num [Complex.normSq_ofNat]
  have cross : (conj α * w).re = 1 := by
    rw [show conj α * w = 2 * (w * conj w) by
      rw [show α = 2 * w from rfl, map_mul, Complex.conj_ofNat]
      ring, Complex.mul_conj, hw]
    norm_num
  have form (k : Fin 2) :
      Complex.normSq (ψ k - α * conj (tetraW j k)) =
        Complex.normSq (ψ k) + Complex.normSq α * Complex.normSq (tetraW j k) -
          2 * (conj α * (tetraW j k * ψ k)).re := by
    rw [Complex.normSq_sub]
    simp only [Complex.normSq_conj, map_mul, starRingEnd_self_apply]
    congr 2
    ring_nf
  have hdefect : (∑ k, Complex.normSq (ψ k - α * conj (tetraW j k))) = 0 := by
    simp_rw [form]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hψ, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
    change 1 + Complex.normSq α * (∑ k, Complex.normSq (tetraW j k)) -
      2 * (conj α * w).re = 0
    rw [hα, cross, Fin.sum_univ_two, tetraW_row_normSq]
    norm_num
  intro k
  have hle : Complex.normSq (ψ k - α * conj (tetraW j k)) ≤
      ∑ l, Complex.normSq (ψ l - α * conj (tetraW j l)) :=
    Finset.single_le_sum (fun l _ => Complex.normSq_nonneg (ψ l - α * conj (tetraW j l)))
      (Finset.mem_univ k)
  rw [hdefect] at hle
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp
    (le_antisymm hle (Complex.normSq_nonneg _)))

/-- Every maximizing phase vector is a phase-flattened column of the actual
tetrahedral projection, up to a common unit phase. -/
theorem tetraW_phase_maximizer_necessity (z : Fin 4 → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hmax : (∑ j, Complex.normSq ((tetraWᴴ *ᵥ z) j)) = 2 + Real.sqrt 3) :
    ∃ (j : Fin 4) (c : ℂ), ‖c‖ = 1 ∧
      ∀ i, z i = c * (tetraP i j / (‖tetraP i j‖ : ℂ)) := by
  obtain ⟨ψ, j, hψ, hpop, halign⟩ := tetraW_phase_maximizer_alignment z hz hmax
  have hj : tetraPopulation ψ j = 1 / 2 := by simpa using hpop j
  let α : ℂ := 2 * (tetraW *ᵥ ψ) j
  have hψrow (k : Fin 2) : ψ k = α * conj (tetraW j k) := row_aligned ψ j hψ hj k
  have hα : α ≠ 0 := by
    have hnon : (tetraW *ᵥ ψ) j ≠ 0 := by
      intro hz'
      change Complex.normSq ((tetraW *ᵥ ψ) j) = _ at hj
      rw [hz'] at hj
      norm_num at hj
    exact mul_ne_zero (by norm_num) hnon
  have ha : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα)
  refine ⟨j, α / (‖α‖ : ℂ), ?_, fun i => ?_⟩
  · simp [Complex.norm_real, hα]
  have he : (tetraW *ᵥ ψ) i = α * tetraP i j := by
    rw [← tetraW_gram]
    simp only [Matrix.mulVec, dotProduct, hψrow, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hi : (tetraW *ᵥ ψ) i ≠ 0 := by
    intro hzero
    have hp := hpop i
    change Complex.normSq ((tetraW *ᵥ ψ) i) = _ at hp
    rw [hzero] at hp
    split at hp <;> norm_num at hp
  have hp : (‖tetraP i j‖ : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply norm_ne_zero_iff.mpr
    intro hzero
    exact hi (by rw [he, hzero, mul_zero])
  have hal := halign i
  rw [he, norm_mul, Complex.ofReal_mul] at hal
  symm
  rw [div_mul_div_comm]
  apply (div_eq_iff (mul_ne_zero ha hp)).2
  rw [hal]
  ring

private theorem tetraP_offdiag_norm (i j : Fin 4) (h : i ≠ j) :
    ‖tetraP i j‖ = 1 / (2 * Real.sqrt 3) := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [tetraP_offdiag_norm_sq i j h, div_pow, mul_pow, one_pow,
    Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
  norm_num

/-- Coordinatewise phase flattening is the threshold phase matrix. -/
theorem tetraP_flatten_eq_phaseMatrix (i j : Fin 4) :
    tetraP i j / (‖tetraP i j‖ : ℂ) = phaseMatrix tetraH i j := by
  by_cases h : i = j
  · subst j
    simp [phaseMatrix, tetraP_diag, tetraH_diag]
  · have hp : tetraP i j = (1 / 2 : ℂ) * tetraH i j := by
      simp [tetraP, tetraGram, h]
    rw [tetraP_offdiag_norm i j h, hp]
    simp only [phaseMatrix, Matrix.add_apply, Matrix.one_apply, if_neg h, zero_add,
      Matrix.smul_apply, smul_eq_mul, rootThree, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hn : (Real.sqrt 3 : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))
    field_simp

/-- Each phase-flattened column attains the bound, with any common unit phase. -/
theorem tetraW_phase_maximizer_attainment (z : Fin 4 → ℂ) (j : Fin 4) (c : ℂ)
    (hc : ‖c‖ = 1) (hz : ∀ i, z i = c * (tetraP i j / (‖tetraP i j‖ : ℂ))) :
    (∑ k, Complex.normSq ((tetraWᴴ *ᵥ z) k)) = 2 + Real.sqrt 3 := by
  let t : ℝ := Real.sqrt 3
  have ht : 0 < t := Real.sqrt_pos.2 (by norm_num)
  have htSq : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let e : Fin 4 → ℂ := Pi.single j 1
  have he : tetraP *ᵥ e = tetraP.col j := by
    simp [e]
  have hform : z = c • ((2 * (t : ℂ)) • (tetraP *ᵥ e) + (1 - (t : ℂ)) • e) := by
    rw [he]
    funext i
    rw [hz]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.col_apply]
    congr 1
    by_cases hij : i = j
    · subst i
      have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      simp only [tetraP_diag, e, Pi.single_eq_same, hn, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat, mul_one]
      ring
    · have hz' : e i = 0 := Pi.single_eq_of_ne hij _
      have hn : ‖tetraP i j‖ = 1 / (2 * t) := tetraP_offdiag_norm i j hij
      have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [hz', hn]
      simp only [mul_zero, add_zero, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp
  have hfix : tetraWᴴ * tetraP = tetraWᴴ := by
    rw [← tetraW_gram, ← Matrix.mul_assoc, tetraW_conjTranspose_mul, Matrix.one_mul]
  have hdual : tetraWᴴ *ᵥ z = (c * (1 + (t : ℂ))) • (tetraWᴴ *ᵥ e) := by
    rw [hform]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hfix]
    module
  have hn : Complex.normSq (c * (1 + (t : ℂ))) = (1 + t) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, hc, one_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + t)]
  have hsum : (∑ k, Complex.normSq ((tetraWᴴ *ᵥ e) k)) = 1 / 2 := by
    simpa only [e, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.normSq_conj, Fin.sum_univ_two] using tetraW_row_normSq j
  rw [hdual]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum, hn, hsum]
  change (1 + t) ^ 2 * (1 / 2) = 2 + t
  nlinarith only [htSq]

/-- The maximizers are exactly the four phase-flattened columns, up to
a common unit phase. -/
theorem tetraW_phase_maximizer_iff (z : Fin 4 → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (∑ k, Complex.normSq ((tetraWᴴ *ᵥ z) k)) = 2 + Real.sqrt 3 ↔
      ∃ (j : Fin 4) (c : ℂ), ‖c‖ = 1 ∧
        ∀ i, z i = c * (tetraP i j / (‖tetraP i j‖ : ℂ)) := by
  constructor
  · exact tetraW_phase_maximizer_necessity z hz
  · rintro ⟨j, c, hc, hj⟩
    exact tetraW_phase_maximizer_attainment z j c hc hj

/-- The four maximizing phase rays are distinct even after quotienting by
a common phase. In fact, no two distinct columns are proportional. -/
theorem tetraPhaseColumns_distinct_mod_phase (j k : Fin 4) (c : ℂ)
    (h : ∀ i, phaseMatrix tetraH i j = c * phaseMatrix tetraH i k) : j = k := by
  by_contra hne
  let M := phaseMatrix tetraH
  let N : PhaseMatrix := 1 - rootThree • tetraH
  have hroot : rootThree * rootThree = 3 := by
    unfold rootThree
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hprod : N * M = (-2 : ℂ) • 1 := by
    simp only [M, N, phaseMatrix, Matrix.sub_mul, Matrix.mul_add, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, tetraH_sq]
    rw [smul_sub, smul_smul, hroot]
    module
  let e (l : Fin 4) : Fin 4 → ℂ := Pi.single l 1
  have hcol (l : Fin 4) : N *ᵥ M.col l = (-2 : ℂ) • e l := by
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hprod,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have he : M.col j = c • M.col k := funext h
  have hv := congrArg (fun v : Fin 4 → ℂ => N *ᵥ v) he
  change N *ᵥ M.col j = N *ᵥ (c • M.col k) at hv
  rw [Matrix.mulVec_smul, hcol, hcol] at hv
  have hj := congrArg (fun v : Fin 4 → ℂ => v j) hv
  simp [e, Pi.single_eq_of_ne hne] at hj

end FixedMarginal
