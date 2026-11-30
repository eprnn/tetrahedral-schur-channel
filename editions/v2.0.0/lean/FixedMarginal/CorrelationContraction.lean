import FixedMarginal.CompleteSchur
import FixedMarginal.TraceDual

/-! Complete trace-norm contraction of Schur channels on arbitrary operators. -/

open scoped Matrix MatrixOrder ComplexOrder

namespace FixedMarginal

open Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- A positive semidefinite Schur symbol with unit diagonal admits the
Stinespring compression associated with any Gram factor. -/
theorem schurWithAncilla_correlation_operator_contraction
    (G : Matrix n n ℂ) (hG : G.PosSemidef) (hd : ∀ i, G i i = 1)
    (Y : Matrix (n × m) (n × m) ℂ) (hY : (1 - Yᴴ * Y).PosSemidef) :
    (1 - (schurWithAncilla G Y)ᴴ * schurWithAncilla G Y).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  subst G
  exact schurWithAncilla_gram_operator_contraction B hd Y hY

private theorem correlation_conjugate_posSemidef
    (G : Matrix n n ℂ) (hG : G.PosSemidef) : (G.map star).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  change (G.map (starRingEnd ℂ)).PosSemidef
  rw [hB, Matrix.map_mul, Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl)]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Complete nuclear-norm contraction for a correlation Schur symbol.
The test matrix may be non-Hermitian and the ancillary index is arbitrary. -/
theorem schurWithAncilla_nuclearNorm_contraction
    (G : Matrix n n ℂ) (hG : G.PosSemidef) (hd : ∀ i, G i i = 1)
    (X : Matrix (n × m) (n × m) ℂ) :
    TraceDual.nuclearNorm (schurWithAncilla G X) ≤ TraceDual.nuclearNorm X := by
  let H : Matrix (n × m) (n × m) ℂ := fun i j => G i.1 j.1
  change TraceDual.nuclearNorm (TraceDual.schur H X) ≤ TraceDual.nuclearNorm X
  apply TraceDual.nuclearNorm_schur_le
  intro Y hY
  change (1 - (schurWithAncilla (G.map star) Y)ᴴ *
    schurWithAncilla (G.map star) Y).PosSemidef
  exact schurWithAncilla_correlation_operator_contraction _ (correlation_conjugate_posSemidef G hG)
    (fun i => by simp [hd i]) Y hY

end FixedMarginal
