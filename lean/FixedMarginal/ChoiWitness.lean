import FixedMarginal.Tetrahedron
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

namespace FixedMarginal

open Matrix
open scoped BigOperators Matrix ComplexOrder

abbrev ChoiIndex := Fin 4 × Fin 4

/-- The matrix of the isometry sending the level basis vector |i⟩ to |ii⟩. -/
def correlatedEmbedding : Matrix ChoiIndex (Fin 4) ℂ :=
  fun x i => if x = (i, i) then 1 else 0

theorem correlatedEmbedding_isometry :
    correlatedEmbeddingᴴ * correlatedEmbedding = 1 := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, correlatedEmbedding, Matrix.one_apply,
    Prod.mk.injEq, eq_comm]

/-- Extend a four-level matrix by zero off the maximally correlated subspace. -/
noncomputable def choiLift (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix ChoiIndex ChoiIndex ℂ :=
  correlatedEmbedding * M * correlatedEmbeddingᴴ

theorem choiLift_mul (M N : Matrix (Fin 4) (Fin 4) ℂ) :
    choiLift M * choiLift N = choiLift (M * N) := by
  simp only [choiLift]
  calc
    _ = correlatedEmbedding * (M * (correlatedEmbeddingᴴ * correlatedEmbedding) * N) *
          correlatedEmbeddingᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [correlatedEmbedding_isometry, Matrix.mul_one]

theorem choiLift_trace (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (choiLift M).trace = M.trace := by
  rw [choiLift, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    correlatedEmbedding_isometry, Matrix.one_mul]

theorem choiLift_adjoint (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (choiLift M)ᴴ = choiLift Mᴴ := by
  simp [choiLift, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The normalized entangled vector (Σᵢ |ii⟩)/2. -/
noncomputable def entangledInput : ChoiIndex → ℂ := fun x => if x.1 = x.2 then 1 / 2 else 0

/-- The vector (U ⊗ I)|Ω⟩, using entries indexed by (output, reference). -/
noncomputable def unitaryChoiVector (U : Matrix (Fin 4) (Fin 4) ℂ) : ChoiIndex → ℂ :=
  fun x => U x.1 x.2 / 2

/-- The channel output on |Ω⟩ for a unitary channel. -/
noncomputable def unitaryChoi (U : Matrix (Fin 4) (Fin 4) ℂ) : Matrix ChoiIndex ChoiIndex ℂ :=
  vecMulVec (unitaryChoiVector U) (star (unitaryChoiVector U))

/-- A Schur multiplier acts on |i⟩⟨j| by the entry Cᵢⱼ. -/
noncomputable def schurChoi (C : Matrix (Fin 4) (Fin 4) ℂ) : Matrix ChoiIndex ChoiIndex ℂ :=
  choiLift ((1 / 4 : ℂ) • C)

theorem unitaryChoiVector_one : unitaryChoiVector 1 = entangledInput := by
  funext x
  by_cases h : x.1 = x.2 <;> simp [unitaryChoiVector, entangledInput, Matrix.one_apply, h]

/-- Applying U to the first subsystem and identity to the second gives
the normalized vectorization of U. -/
theorem unitaryChoiVector_from_entangled (U : Matrix (Fin 4) (Fin 4) ℂ) :
    (fun x y : ChoiIndex => U x.1 y.1 * (if x.2 = y.2 then 1 else 0)) *ᵥ entangledInput =
      unitaryChoiVector U := by
  funext x
  simp only [Matrix.mulVec, dotProduct, unitaryChoiVector, entangledInput,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [mul_ite, Finset.sum_ite_eq, div_eq_mul_inv, eq_comm]

/-- The vectorized channel output is normalized for every right-unitary U. -/
theorem unitaryChoi_trace (U : Matrix (Fin 4) (Fin 4) ℂ) (hU : U * Uᴴ = 1) :
    (unitaryChoi U).trace = 1 := by
  rw [unitaryChoi, Matrix.trace_vecMulVec]
  have hsum (i : Fin 4) : (∑ j, U i j * star (U i j)) = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i i) hU
  simp only [dotProduct, unitaryChoiVector, Pi.star_apply, Fintype.sum_prod_type,
    star_div₀, star_ofNat]
  calc
    _ = ∑ i : Fin 4, (∑ j : Fin 4, U i j * star (U i j)) / 4 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 1 := by
      simp only [hsum, Fin.sum_univ_four]
      norm_num

theorem unitaryChoi_positive (U : Matrix (Fin 4) (Fin 4) ℂ) :
    (unitaryChoi U).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

/-- Unit-diagonal Schur multipliers give trace-one normalized Choi matrices. -/
theorem schurChoi_trace (C : Matrix (Fin 4) (Fin 4) ℂ) (hC : ∀ i, C i i = 1) :
    (schurChoi C).trace = 1 := by
  rw [schurChoi, choiLift_trace]
  norm_num [Matrix.trace, Matrix.smul_apply, hC]


/-- A positive Schur multiplier gives a positive normalized Choi matrix. -/
theorem schurChoi_positive (C : Matrix (Fin 4) (Fin 4) ℂ) (hC : C.PosSemidef) :
    (schurChoi C).PosSemidef := by
  have h := (hC.smul (show (0 : ℝ) ≤ 1 / 4 by norm_num)).conjTranspose_mul_mul_same
    correlatedEmbeddingᴴ
  have key : (1 / 4 : ℝ) • C = (1 / 4 : ℂ) • C := by
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul]
  simpa only [key, Matrix.conjTranspose_conjTranspose, schurChoi, choiLift] using h


theorem choiLift_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (x y : ChoiIndex) :
    choiLift M x y = if x.1 = x.2 ∧ y.1 = y.2 then M x.1 y.1 else 0 := by
  have hleft (j : Fin 4) :
      (correlatedEmbedding * M) x j = if x.1 = x.2 then M x.1 j else 0 := by
    rcases x with ⟨a, b⟩
    by_cases h : a = b
    · subst b
      simp [Matrix.mul_apply, correlatedEmbedding, Prod.mk.injEq]
    · have hn (i : Fin 4) : ¬ (a = i ∧ b = i) := fun hi => h (hi.1.trans hi.2.symm)
      simp [Matrix.mul_apply, correlatedEmbedding, h, Prod.mk.injEq, hn]
  rcases y with ⟨a, b⟩
  by_cases h : a = b
  · subst b
    rw [choiLift, Matrix.mul_apply]
    simp [hleft, Matrix.conjTranspose_apply, correlatedEmbedding, Prod.mk.injEq]
  · have hn (i : Fin 4) : ¬ (a = i ∧ b = i) := fun hi => h (hi.1.trans hi.2.symm)
    simp [choiLift, Matrix.mul_apply, Matrix.conjTranspose_apply, correlatedEmbedding,
      h, Prod.mk.injEq, hn]

/-- The lifted Schur matrix is exactly the entrywise Schur action on the
density matrix of the entangled input, on the output subsystem only. -/
theorem schurChoi_from_entangled (C : Matrix (Fin 4) (Fin 4) ℂ) (x y : ChoiIndex) :
    schurChoi C x y =
      C x.1 y.1 * vecMulVec entangledInput (star entangledInput) x y := by
  rw [schurChoi, choiLift_apply]
  by_cases hx : x.1 = x.2 <;> by_cases hy : y.1 = y.2 <;>
    simp [hx, hy, entangledInput, Matrix.vecMulVec_apply, Matrix.smul_apply]; ring

/-- The compression of the vectorized unitary consists of its diagonal
amplitudes, divided by two for normalization. -/
theorem compress_unitaryChoiVector (U : Matrix (Fin 4) (Fin 4) ℂ) :
    correlatedEmbeddingᴴ *ᵥ unitaryChoiVector U =
      (1 / 2 : ℂ) • (fun i => U i i) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, correlatedEmbedding,
    unitaryChoiVector, Finset.sum_ite_eq', div_eq_mul_inv, mul_comm]

/-- Measuring a lifted matrix against the unitary channel output reduces to
the diagonal quadratic form, with factor 1/4 from the normalized input. -/
theorem unitaryChoi_witness (P U : Matrix (Fin 4) (Fin 4) ℂ) :
    let d := fun i => U i i
    ((choiLift P * unitaryChoi U).trace).re = (star d ⬝ᵥ P *ᵥ d).re / 4 := by
  dsimp only
  rw [unitaryChoi, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [choiLift, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec]
  have hstar := Matrix.star_mulVec correlatedEmbeddingᴴ (unitaryChoiVector U)
  rw [Matrix.conjTranspose_conjTranspose] at hstar
  rw [← hstar, compress_unitaryChoiVector]
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
  simp
  ring

/-- The projection and its complement are positive, so the witness is a
physical binary effect. -/
theorem choiLift_projection_effect (P : Matrix (Fin 4) (Fin 4) ℂ)
    (hP : Pᴴ = P) (hSq : P * P = P) :
    (choiLift P).PosSemidef ∧ (1 - choiLift P).PosSemidef := by
  let E := choiLift P
  have hE : Eᴴ = E := by simp [E, choiLift_adjoint, hP]
  have hE2 : E * E = E := by simp [E, choiLift_mul, hSq]
  have hC : (1 - E)ᴴ = 1 - E := by simp [Matrix.conjTranspose_sub, hE]
  have hC2 : (1 - E) * (1 - E) = 1 - E := by
    simp [sub_mul, mul_sub, hE2]
  constructor
  · simpa only [hE, hE2] using Matrix.posSemidef_self_mul_conjTranspose E
  · change (1 - E).PosSemidef
    have h := Matrix.posSemidef_self_mul_conjTranspose (1 - E)
    have key : (1 - E) * (1 - E)ᴴ = 1 - E := by rw [hC, hC2]
    rwa [key] at h

/-- The target witness probability with complete-dephasing fraction λ. -/
theorem tetraSchurChoi_witness (fraction : ℝ) :
    ((choiLift tetraP * schurChoi (((1 - (fraction : ℂ)) • tetraGram) + (fraction : ℂ) • 1)).trace).re =
      1 - fraction / 2 := by
  rw [schurChoi, choiLift_mul, choiLift_trace]
  rw [tetraGram_eq_two_smul_tetraP]
  simp only [Matrix.mul_smul, Matrix.mul_add, tetraP_sq, Matrix.mul_one, smul_add,
    smul_smul, Matrix.trace_add, Matrix.trace_smul, tetraP_trace, smul_eq_mul]
  simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
  ring

end FixedMarginal
