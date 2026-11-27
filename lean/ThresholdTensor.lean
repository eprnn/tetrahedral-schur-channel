import FixedMarginal.CollectiveUpper
import FixedMarginal.DiamondTheorem

open Matrix
open scoped BigOperators Matrix Kronecker

namespace ThresholdTensor

open FixedMarginal FixedMarginal.CollectiveUpper FixedMarginal.TraceDual

/-- Product draws from a finite phase ensemble. The sites are independent. -/
noncomputable def independent {I ι A : Type*} [Fintype I] [DecidableEq I] [Fintype ι]
    (C : PhaseMixture A ι) : PhaseMixture (I → A) (I → ι) where
  weight j := ∏ i, C.weight (j i)
  phase j x := ∏ i, C.phase (j i) (x i)
  nonnegative j := Finset.prod_nonneg fun i _ => C.nonnegative (j i)
  total := by
    rw [← Fintype.prod_sum (κ := fun _ : I => ι) (fun _ j => C.weight j)]
    simp only [C.total, Finset.prod_const_one]
  unit j x := by simp [norm_prod, C.unit]

/-- The matrix symbol for the tensor product in the product basis. -/
noncomputable def tensorSymbol {I A : Type*} [Fintype I] (M : Matrix A A ℂ) :
    Matrix (I → A) (I → A) ℂ := fun x y => ∏ i, M (x i) (y i)

theorem independent_symbol {I ι A : Type*} [Fintype I] [DecidableEq I] [Fintype ι]
    (C : PhaseMixture A ι) :
    (independent (I := I) C).symbol = tensorSymbol (I := I) C.symbol := by
  ext x y
  change (∑ j : I → ι, ((∏ i, C.weight (j i) : ℝ) : ℂ) *
      ((∏ i, C.phase (j i) (x i)) * star (∏ i, C.phase (j i) (y i)))) =
    ∏ i, ∑ j : ι, (C.weight j : ℂ) * (C.phase j (x i) * star (C.phase j (y i)))
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.ofReal_prod, star_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]

/-- The certified tetrahedral threshold interpolation with complete dephasing. -/
private theorem one_use (noise : ℝ) (hl : 1 - Real.sqrt 3 / 2 ≤ noise) (hh : noise ≤ 1) :
    ∃ C : PhaseMixture (Fin 4) (Fin 4 ⊕ Fin 4), C.symbol = radialSymbol (1 - noise) := by
  let t := (1 - noise) / (Real.sqrt 3 / 2)
  have hden : 0 < Real.sqrt 3 / 2 := by positivity
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hh) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  obtain ⟨p, z, hp, hsum, hz, hsymbol⟩ := phaseMatrix_convex_decomposition
    tetraH tetraH_herm tetraH_sq tetraH_diag tetraH_offdiag_norm t ht0 ht1
  let C : PhaseMixture (Fin 4) (Fin 4 ⊕ Fin 4) := ⟨p, z, hp, hsum, hz⟩
  refine ⟨C, ?_⟩
  have hc : C.symbol = ∑ j, (p j : ℂ) • phaseOuter (z j) := by
    ext i j
    simp [C, PhaseMixture.symbol, phaseOuter, Matrix.sum_apply]
  have hscale : (t : ℂ) * rootThree / 2 = (1 - noise : ℝ) := by
    have he : t * (Real.sqrt 3 / 2) = 1 - noise := div_mul_cancel₀ _ hden.ne'
    simpa only [rootThree, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      mul_div_assoc] using congrArg (fun r : ℝ => (r : ℂ)) he
  rw [hc, hsymbol]
  ext i j
  simp only [radialSymbol, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    hscale, Complex.ofReal_sub, Complex.ofReal_one]

/-- Every tensor power of the actual radial channel is mixed-unitary in the
closed noise interval from the tetrahedral threshold to full dephasing. -/
theorem threshold_tensor_mixed_unitary (n : ℕ) (noise : ℝ)
    (hl : 1 - Real.sqrt 3 / 2 ≤ noise) (hh : noise ≤ 1) :
    ∃ C : PhaseMixture (Fin n → Fin 4) (Fin n → Fin 4 ⊕ Fin 4),
      C.symbol = tensorSymbol (I := Fin n) (radialSymbol (1 - noise)) := by
  obtain ⟨C, hC⟩ := one_use noise hl hh
  exact ⟨independent C, (independent_symbol C).trans (congrArg tensorSymbol hC)⟩

/-- The same finite weights implement the target on every finite ancilla and
every input matrix. This is exact equality of channel actions. -/
theorem threshold_tensor_action (n : ℕ) (noise : ℝ)
    (hl : 1 - Real.sqrt 3 / 2 ≤ noise) (hh : noise ≤ 1) :
    ∃ C : PhaseMixture (Fin n → Fin 4) (Fin n → Fin 4 ⊕ Fin 4),
      (∀ j, diagonal (C.phase j) * (diagonal (C.phase j))ᴴ = 1) ∧
      ∀ (m : Type) [Fintype m] [DecidableEq m]
        (X : Matrix ((Fin n → Fin 4) × m) ((Fin n → Fin 4) × m) ℂ),
        schurWithAncilla (tensorSymbol (I := Fin n) (radialSymbol (1 - noise))) X =
          ∑ j, (C.weight j : ℂ) •
            ((diagonal (C.phase j) ⊗ₖ (1 : Matrix m m ℂ)) * X *
              (diagonal (C.phase j) ⊗ₖ (1 : Matrix m m ℂ))ᴴ) := by
  obtain ⟨C, hC⟩ := threshold_tensor_mixed_unitary n noise hl hh
  refine ⟨C, C.diagonal_unitary, ?_⟩
  intro m _ _ X
  rw [← hC, C.action]

#print axioms threshold_tensor_mixed_unitary
#print axioms threshold_tensor_action

end ThresholdTensor
