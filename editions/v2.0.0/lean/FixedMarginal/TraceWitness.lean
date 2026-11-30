import FixedMarginal.TraceDual
import FixedMarginal.ChoiWitness
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open Matrix
open scoped BigOperators Matrix ComplexOrder

namespace FixedMarginal.TraceDual

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A binary projection supplies a contraction by assigning signs to its two outcomes. -/
theorem binaryProjection_isContraction (E : Matrix n n ℂ)
    (hE : E.IsHermitian) (hproj : E * E = E) :
    IsContraction (E + E - 1) := by
  have hY : (E + E - 1).IsHermitian := (hE.add hE).sub Matrix.isHermitian_one
  have hsq : (E + E - 1) * (E + E - 1) = 1 := by
    simp only [sub_mul, mul_sub, add_mul, mul_add, hproj, Matrix.mul_one, Matrix.one_mul]
    abel
  change (1 - (E + E - 1)ᴴ * (E + E - 1)).PosSemidef
  rw [hY.eq, hsq, sub_self]
  exact Matrix.PosSemidef.zero

/-- The trace-norm lower bound supplied by a binary projector on a trace-zero difference. -/
theorem traceNuclear_binary_witness (E X : Matrix n n ℂ)
    (hE : E.IsHermitian) (hproj : E * E = E) (htr : X.trace = 0) :
    2 * (E * X).trace.re ≤ nuclearNorm X := by
  have hY : (E + E - 1).IsHermitian := (hE.add hE).sub Matrix.isHermitian_one
  have hw := tracePair_le_nuclearNorm (X := X) (binaryProjection_isContraction E hE hproj)
  simpa [tracePair, hY.eq, sub_mul, add_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_add, htr, two_mul] using hw

/-- A pure density matrix of a normalized complex vector has unit nuclear norm. -/
theorem pureDensity_nuclearNorm_eq_one (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    nuclearNorm (Matrix.vecMulVec v (star v)) = 1 := by
  apply le_antisymm
  · apply nuclearNorm_le
    intro Y hY
    let w := Y *ᵥ v
    have hcontract : 0 ≤ (star v ⬝ᵥ ((1 - Yᴴ * Y) *ᵥ v)).re :=
      hY.re_dotProduct_nonneg v
    have hw : (star w ⬝ᵥ w).re ≤ 1 := by
      have hrewrite : star v ⬝ᵥ ((1 - Yᴴ * Y) *ᵥ v) = 1 - star w ⬝ᵥ w := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hv, ← Matrix.mulVec_mulVec,
          dotProduct_mulVec, ← Matrix.star_mulVec]
      rw [hrewrite, Complex.sub_re, Complex.one_re] at hcontract
      linarith
    have hcross : (star w ⬝ᵥ v).re = (star v ⬝ᵥ w).re := by
      rw [star_dotProduct w v, Complex.star_def, Complex.conj_re]
    have hnonneg := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (v - w))).1
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, Complex.sub_re,
      Complex.sub_re, Complex.sub_re, hcross, hv, Complex.one_re] at hnonneg
    have hp : tracePair Y (Matrix.vecMulVec v (star v)) = (star v ⬝ᵥ w).re := by
      rw [tracePair, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm,
        dotProduct_mulVec, ← Matrix.star_mulVec, hcross]
    rw [hp]
    linarith
  · have hle := tracePair_le_nuclearNorm (X := Matrix.vecMulVec v (star v)) one_contraction
    simpa [tracePair, Matrix.trace_vecMulVec, dotProduct_comm v (star v), hv] using hle

/-- The input used to test the diamond-norm supremum is normalized in nuclear norm. -/
theorem entangledInput_density_traceNuclear_eq_one :
    nuclearNorm (Matrix.vecMulVec entangledInput (star entangledInput)) = 1 := by
  apply pureDensity_nuclearNorm_eq_one
  have htr := unitaryChoi_trace 1 (by simp)
  simpa [unitaryChoi, unitaryChoiVector_one, Matrix.trace_vecMulVec,
    dotProduct_comm entangledInput (star entangledInput)] using htr

end FixedMarginal.TraceDual
