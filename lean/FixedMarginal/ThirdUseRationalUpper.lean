import FixedMarginal.ThirdUseRationalPhase
import FixedMarginal.ThirdUseUpper

/-! The rational-phase improvement to the three-use diamond upper bound. -/

open scoped Matrix Kronecker

namespace FixedMarginal

open Matrix TraceDual

/-- The explicit uniform orbit of the rational-phase seed. -/
noncomputable def thirdUseRationalUpperMixture :=
  thirdUsePhaseUpperMixture thirdUseRationalPhase thirdUseRationalPhase_unit

/-- The exact radical upper bound from the rational-phase orbit. -/
theorem thirdUse_rational_bound_eq :
    2 * (1 - thirdUseRationalWeight) = (22326979 - 10694120*Real.sqrt 3)/21307456 := by
  unfold thirdUseRationalWeight
  linarith

/-- A constructive unhalved diamond upper bound on the full finite-ancilla nuclear unit ball. -/
theorem thirdUse_rational_diamond_upper {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix (ThirdUseUpperIndex × m) (ThirdUseUpperIndex × m) ℂ) (hX : nuclearNorm X ≤ 1) :
    nuclearNorm (schurWithAncilla (tetraGram ⊗ₖ (tetraGram ⊗ₖ tetraGram)) X -
      schurWithAncilla thirdUseRationalUpperMixture.symbol X) ≤
      (22326979 - 10694120*Real.sqrt 3)/21307456 := by
  rw [← thirdUse_rational_bound_eq]
  exact thirdUse_phase_diamond_upper thirdUseRationalPhase thirdUseRationalPhase_unit
    thirdUseRationalWeight thirdUseRationalWeight_lt_one thirdUseRationalPhase_energy X hX

/-- The rational-phase bound rounds upward to 0.1785393722161
and strictly improves the fourth-root radical. -/
theorem thirdUse_rational_upper_outward :
    (22326979 - 10694120*Real.sqrt 3)/21307456 < (1785393722161/10^13 : ℝ) ∧
      (22326979 - 10694120*Real.sqrt 3)/21307456 < 67/64 - Real.sqrt 3/2 := by
  have h : (17320508075688772/10^16 : ℝ) < Real.sqrt 3 := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  constructor <;> linarith only [h]

#print axioms thirdUse_rational_diamond_upper
#print axioms thirdUse_rational_upper_outward

end FixedMarginal
