import FixedMarginal.ChoiWitness
import FixedMarginal.FrameBound
import FixedMarginal.Polydisc

open scoped BigOperators Matrix

namespace FixedMarginal

/-- The single Choi projection bounds the response of an arbitrary unitary channel. -/
theorem tetra_unitary_witness_bound (U : Matrix (Fin 4) (Fin 4) ℂ)
    (hU : U * Uᴴ = 1) :
    ((choiLift tetraP * unitaryChoi U).trace).re ≤ (2 + Real.sqrt 3) / 4 := by
  rw [unitaryChoi_witness]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h := gram_quadratic_eq tetraWᴴ (fun i => U i i)
  rw [Matrix.conjTranspose_conjTranspose, tetraW_gram] at h
  rw [h]
  exact unitary_diagonal_gram_le (tetraWᴴ).mulVecLin (2 + Real.sqrt 3)
    (fun z hz => tetraW_flat_norm_sq_le z hz) U hU

/-- The target acceptance minus that of any finite probability mixture of unitary
channels. The same preparation and binary measurement work for every competitor. -/
theorem tetra_mixed_unitary_witness_gap {ι : Type*} [Fintype ι]
    (fraction : ℝ) (p : ι → ℝ) (U : ι → Matrix (Fin 4) (Fin 4) ℂ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hU : ∀ i, U i * (U i)ᴴ = 1) :
    (1 - Real.sqrt 3 / 2 - fraction) / 2 ≤
      ((choiLift tetraP * schurChoi (((1 - (fraction : ℂ)) • tetraGram) + (fraction : ℂ) • 1)).trace).re -
        ∑ i, p i * ((choiLift tetraP * unitaryChoi (U i)).trace).re := by
  rw [tetraSchurChoi_witness]
  have hcap : (∑ i, p i * ((choiLift tetraP * unitaryChoi (U i)).trace).re) ≤
      ∑ i, p i * ((2 + Real.sqrt 3) / 4) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (tetra_unitary_witness_bound (U i) (hU i)) (hp i))
  rw [← Finset.sum_mul, hs, one_mul] at hcap
  linarith

end FixedMarginal
