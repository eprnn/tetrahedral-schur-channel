import CollectiveClassification
import CollectiveOrbitRigidity

/-! Equality for the physical product Choi witness. -/

open Matrix
open scoped BigOperators Matrix Kronecker

namespace FixedMarginal
namespace CollectiveTwoUseEquality

open CollectiveClassification CollectiveOrbitRigidity

private abbrev System := ProductSicIndex
private abbrev Joint := System × System

/-- Full classification of joint unitaries attaining the product quadratic. -/
theorem productSic_unitary_eq_orbit (U : Matrix System System ℂ) (hU : U * Uᴴ = 1)
    (heq : let d := fun i => U i i
      (star d ⬝ᵥ productProjector *ᵥ d).re = 4 * (2 + Real.sqrt 3)) :
    ∃ (r : Fin 12) (c : ℂ), ‖c‖ = 1 ∧
      U = diagonal (fun i => c * tetraCollectivePhase r i) := by
  obtain ⟨hunit, hdiag⟩ := productSic_unitary_eq_diagonal U hU heq
  obtain ⟨k, u, hk, hu, hP, hphase⟩ :=
    productSic_phase_monomial_data (fun i => U i i) hunit heq
  obtain ⟨r, hr, hrow⟩ := tetraP_conjugate_monomial_classification k hk u hu hP
  refine ⟨r, u 0, hu 0, ?_⟩
  calc
    U = diagonal (fun i => U i i) := hdiag
    _ = _ := by
      congr 1
      funext ij
      obtain ⟨i, j⟩ := ij
      have hk' : tetraSwap (k i) = tetraTwirlPerm r i := congrFun hr i
      rw [hphase i j, phaseMatrix_swap_transpose j (k i), hk', hrow i,
        tetraCollectivePhase_monomial]
      ring

/-- The normalized maximally entangled vector on the sixteen-level system. -/
noncomputable def twoUseInput : Joint → ℂ :=
  fun x => if x.1 = x.2 then 1 / 4 else 0

noncomputable def twoUseChoiAmplitude (U : Matrix System System ℂ) : Joint → ℂ :=
  fun x => U x.1 x.2 / 4

theorem twoUseChoiAmplitude_from_input (U : Matrix System System ℂ) :
    (U ⊗ₖ (1 : Matrix System System ℂ)) *ᵥ twoUseInput = twoUseChoiAmplitude U := by
  funext x
  obtain ⟨a, b⟩ := x
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [twoUseInput, twoUseChoiAmplitude, Matrix.one_apply, div_eq_mul_inv]

noncomputable def twoUseChoiOutput (U : Matrix System System ℂ) : Matrix Joint Joint ℂ :=
  vecMulVec (twoUseChoiAmplitude U) (star (twoUseChoiAmplitude U))

/-- The product projector lifted into the correlated Choi output subspace. -/
noncomputable def twoUseChoiWitness : Matrix Joint Joint ℂ := thirdUseLift productProjector

theorem twoUseChoiWitness_isEffect : IsEffect twoUseChoiWitness := by
  apply thirdUseLift_isEffect
  · simp [productProjector, Matrix.conjTranspose_kronecker, tetraP_herm]
  · rw [productProjector, ← Matrix.mul_kronecker_mul, tetraP_sq]

theorem twoUse_unitary_choi_witness (U : Matrix System System ℂ) :
    let d := fun i => U i i
    ((twoUseChoiWitness * twoUseChoiOutput U).trace).re =
      (star d ⬝ᵥ productProjector *ᵥ d).re / 16 := by
  dsimp only
  let ψ := twoUseChoiAmplitude U
  have hcompress : (thirdUseEmbedding : Matrix Joint System ℂ)ᴴ *ᵥ ψ =
      (1 / 4 : ℂ) • (fun i => U i i) := by
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, thirdUseEmbedding, ψ,
      twoUseChoiAmplitude, Finset.sum_ite_eq', div_eq_mul_inv, mul_comm]
  change ((twoUseChoiWitness * vecMulVec ψ (star ψ)).trace).re = _
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [twoUseChoiWitness, thirdUseLift, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec]
  have hstar := Matrix.star_mulVec (thirdUseEmbedding : Matrix Joint System ℂ)ᴴ ψ
  rw [Matrix.conjTranspose_conjTranspose] at hstar
  rw [← hstar, hcompress, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
  simp
  ring

theorem twoUse_unitary_choi_witness_le (U : Matrix System System ℂ) (hU : U * Uᴴ = 1) :
    ((twoUseChoiWitness * twoUseChoiOutput U).trace).re ≤ (2 + Real.sqrt 3) / 4 := by
  rw [twoUse_unitary_choi_witness]
  have h := productSic_unitary_le U hU
  dsimp only at h
  linarith

/-- Equality in the physical Choi witness for an arbitrary joint unitary
forces one of the twelve tetrahedral orbit phase rays. -/
theorem twoUse_unitary_choi_witness_eq_orbit (U : Matrix System System ℂ) (hU : U * Uᴴ = 1)
    (heq : ((twoUseChoiWitness * twoUseChoiOutput U).trace).re = (2 + Real.sqrt 3) / 4) :
    ∃ (r : Fin 12) (c : ℂ), ‖c‖ = 1 ∧
      U = diagonal (fun i => c * tetraCollectivePhase r i) := by
  apply productSic_unitary_eq_orbit U hU
  rw [twoUse_unitary_choi_witness] at heq
  dsimp only
  linarith

#print axioms productSic_unitary_eq_orbit
#print axioms twoUseChoiAmplitude_from_input
#print axioms twoUseChoiWitness_isEffect
#print axioms twoUse_unitary_choi_witness_le
#print axioms twoUse_unitary_choi_witness_eq_orbit

end CollectiveTwoUseEquality
end FixedMarginal
