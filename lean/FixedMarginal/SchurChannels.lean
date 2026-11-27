import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import FixedMarginal.ChannelDistance

/-! Positive, trace-preserving Schur actions at every finite ancillary dimension. -/

open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace FixedMarginal

open Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Apply a Schur multiplier on the first register and the identity on the second. -/
def schurWithAncilla (G : Matrix n n ℂ) (ρ : Matrix (n × m) (n × m) ℂ) :
    Matrix (n × m) (n × m) ℂ :=
  fun a b => G a.1 b.1 * ρ a b

/-- An explicit diagonal Kraus sum, valid for every finite ancillary register. -/
theorem schurWithAncilla_eq_kraus_sum
    (B : Matrix n n ℂ) (ρ : Matrix (n × m) (n × m) ℂ) :
    schurWithAncilla (Bᴴ * B) ρ =
      ∑ i, (diagonal (fun a : n × m => B i a.1))ᴴ * ρ *
        diagonal (fun a : n × m => B i a.1) := by
  ext a b
  simp only [schurWithAncilla, Matrix.sum_apply, diagonal_conjTranspose,
    diagonal_mul, mul_diagonal, Pi.star_apply]
  rw [mul_apply, Finset.sum_mul]
  simp only [conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A positive semidefinite Schur symbol yields positivity for all finite ancillary sizes. -/
theorem schurWithAncilla_posSemidef {G : Matrix n n ℂ}
    {ρ : Matrix (n × m) (n × m) ℂ} (hG : G.PosSemidef) (hρ : ρ.PosSemidef) :
    (schurWithAncilla G ρ).PosSemidef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
  rw [Matrix.star_eq_conjTranspose, schurWithAncilla_eq_kraus_sum]
  apply Matrix.nonneg_iff_posSemidef.mp
  exact Finset.sum_nonneg (fun _ _ => (hρ.conjTranspose_mul_mul_same _).nonneg)

omit [DecidableEq n] [DecidableEq m] in
/-- Unit diagonal of the Schur symbol makes the lifted action trace preserving. -/
theorem schurWithAncilla_trace {G : Matrix n n ℂ}
    (hG : ∀ i, G i i = 1) (ρ : Matrix (n × m) (n × m) ℂ) :
    (schurWithAncilla G ρ).trace = ρ.trace := by
  simp [Matrix.trace, schurWithAncilla, hG]

private theorem outcomeGap_nonneg_of_posSemidef
    {d : Type*} [Fintype d] [DecidableEq d] {E ρ : Matrix d d ℂ}
    (hE : E.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ outcomeGap E ρ := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have h := (hE.mul_mul_conjTranspose_same R).trace_nonneg
  have h' : 0 ≤ (R * E * Rᴴ).trace.re := (Complex.nonneg_iff.mp h).1
  unfold outcomeGap
  rwa [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]

/-- Every effect applied to a normalized positive state gives a probability. -/
theorem outcomeGap_mem_unitInterval {d : Type*} [Fintype d] [DecidableEq d]
    {E ρ : Matrix d d ℂ} (hE : IsEffect E) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    0 ≤ outcomeGap E ρ ∧ outcomeGap E ρ ≤ 1 := by
  refine ⟨outcomeGap_nonneg_of_posSemidef hE.1 hρ, ?_⟩
  have h := outcomeGap_nonneg_of_posSemidef hE.2 hρ
  simpa [outcomeGap, Matrix.sub_mul, Matrix.trace_sub, ht, sub_nonneg] using h

/-- The two channel symbols are twice the complementary projections. -/
theorem projection_schur_symbols {P : Matrix n n ℂ}
    (hP : Pᴴ = P) (hPP : P * P = P) (hd : ∀ i, P i i = 1 / 2) :
    ((2 : ℂ) • P).PosSemidef ∧ (∀ i, ((2 : ℂ) • P) i i = 1) ∧
      ((2 : ℂ) • (1 - P)).PosSemidef ∧ (∀ i, ((2 : ℂ) • (1 - P)) i i = 1) := by
  have hQ : (1 - P)ᴴ = 1 - P := by simp [hP]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, hPP]
    abel
  have hposP : P.PosSemidef := by
    simpa only [hP, hPP] using Matrix.posSemidef_self_mul_conjTranspose P
  have hposQ : (1 - P).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (1 - P)
    rwa [hQ, hQQ] at h
  refine ⟨hposP.smul (by norm_num), ?_, hposQ.smul (by norm_num), ?_⟩
  · intro i
    norm_num [hd]
  · intro i
    norm_num [hd]

/-- The full finite-ancilla upper bound follows from the difference of two channel
probabilities, rather than a postulated bound on a signed matrix pairing. -/
theorem schur_projection_difference_upper {P : Matrix n n ℂ}
    (hP : Pᴴ = P) (hPP : P * P = P) (hd : ∀ i, P i i = 1 / 2)
    {E ρ : Matrix (n × m) (n × m) ℂ} (hE : IsEffect E)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (t tStar : ℝ) (hOrder : tStar ≤ t) :
    |outcomeGap E (schurWithAncilla
        ((1 + (t : ℂ) • ((2 : ℂ) • P - 1)) -
          (1 + (tStar : ℂ) • ((2 : ℂ) • P - 1))) ρ)| ≤ (t - tStar) / 2 := by
  let A := (2 : ℂ) • P
  let B := (2 : ℂ) • (1 - P)
  obtain ⟨hA, ha, hB, hb⟩ := projection_schur_symbols hP hPP hd
  have pa := outcomeGap_mem_unitInterval hE (schurWithAncilla_posSemidef hA hρ)
    ((schurWithAncilla_trace ha _).trans ht)
  have pb := outcomeGap_mem_unitInterval hE (schurWithAncilla_posSemidef hB hρ)
    ((schurWithAncilla_trace hb _).trans ht)
  have hLift :
      schurWithAncilla
        ((1 + (t : ℂ) • ((2 : ℂ) • P - 1)) -
          (1 + (tStar : ℂ) • ((2 : ℂ) • P - 1))) ρ =
      (((t - tStar) / 2 : ℝ) : ℂ) •
        (schurWithAncilla A ρ - schurWithAncilla B ρ) := by
    ext i j
    simp only [schurWithAncilla, A, B, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat]
    ring
  rw [hLift]
  have hGap :
      outcomeGap E ((((t - tStar) / 2 : ℝ) : ℂ) •
          (schurWithAncilla A ρ - schurWithAncilla B ρ)) =
        (t - tStar) / 2 *
          (outcomeGap E (schurWithAncilla A ρ) - outcomeGap E (schurWithAncilla B ρ)) := by
    rw [outcomeGap, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub]
    simp [outcomeGap]
  rw [hGap, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hOrder) (by norm_num))]
  exact mul_le_of_le_one_right (div_nonneg (sub_nonneg.mpr hOrder) (by norm_num))
    (abs_le.mpr ⟨by linarith [pa.1, pb.2], by linarith [pa.2, pb.1]⟩)

end FixedMarginal
