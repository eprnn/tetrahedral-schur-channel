import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith

/-! Finite-dimensional state discrimination and ancilla-assisted operational distance. -/

namespace FixedMarginal

open Matrix Complex
open scoped BigOperators ComplexOrder Matrix Kronecker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A two-outcome detector is specified by its first effect. -/
def IsEffect (E : Matrix n n ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- Trace-norm formula for Hermitian matrices. -/
noncomputable def hermitianTraceNorm {A : Matrix n n ℂ} (hA : A.IsHermitian) : ℝ :=
  ∑ i, |hA.eigenvalues i|

/-- The signed difference of the first-outcome frequencies. -/
noncomputable def outcomeGap (E A : Matrix n n ℂ) : ℝ :=
  (Matrix.trace (E * A)).re

private theorem gap_in_eigenbasis {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (E : Matrix n n ℂ) :
    outcomeGap E A =
      ∑ i, ((star (↑hA.eigenvectorUnitary : Matrix n n ℂ) *
        E * (↑hA.eigenvectorUnitary : Matrix n n ℂ)) i i).re * hA.eigenvalues i := by
  let U : Matrix n n ℂ := ↑hA.eigenvectorUnitary
  let D : Matrix n n ℂ := diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hD : A = U * D * star U := hA.spectral_theorem
  unfold outcomeGap
  calc
    (E * A).trace.re = (E * (U * D * star U)).trace.re :=
      congrArg (fun M => (E * M).trace.re) hD
    _ = ∑ i, ((star U * E * U) i i).re * hA.eigenvalues i := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      simp [Matrix.trace, D, Matrix.mul_diagonal, ← Matrix.mul_assoc]

/-- No effect beats the sum of the positive eigenvalues. -/
theorem outcomeGap_le_positiveSum {A E : Matrix n n ℂ} (hA : A.IsHermitian)
    (hE : IsEffect E) : outcomeGap E A ≤ ∑ i, max 0 (hA.eigenvalues i) := by
  let U : Matrix n n ℂ := ↑hA.eigenvectorUnitary
  have hunit : star U * U = 1 := unitary.coe_star_mul_self _
  have h0 : (star U * E * U).PosSemidef := hE.1.conjTranspose_mul_mul_same U
  have h1 : (1 - star U * E * U).PosSemidef := by
    have h := hE.2.conjTranspose_mul_mul_same U
    simp only [Matrix.sub_mul, Matrix.mul_sub] at h
    simpa [hunit, ← Matrix.star_eq_conjTranspose] using h
  rw [gap_in_eigenbasis hA E]
  apply Finset.sum_le_sum
  intro i _
  have diag_nonneg {M : Matrix n n ℂ} (hM : M.PosSemidef) : 0 ≤ (M i i).re := by
    simpa only [mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct, one_mul,
      col_apply] using hM.re_dotProduct_nonneg (Pi.single i 1)
  have hlo : 0 ≤ ((star U * E * U) i i).re := diag_nonneg h0
  have hhi : ((star U * E * U) i i).re ≤ 1 := by
    have h : 0 ≤ ((1 - star U * E * U) i i).re := diag_nonneg h1
    simpa [sub_nonneg] using h
  change ((star U * E * U) i i).re * hA.eigenvalues i ≤ _
  by_cases h : 0 ≤ hA.eigenvalues i
  · rw [max_eq_right h]
    simpa using mul_le_mul_of_nonneg_right hhi h
  · rw [max_eq_left (le_of_not_ge h)]
    exact mul_nonpos_of_nonneg_of_nonpos hlo (le_of_not_ge h)

/-- The spectral projection onto the strictly positive eigenvalues attains the bound. -/
theorem exists_effect_gap_eq_positiveSum {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ E : Matrix n n ℂ, IsEffect E ∧
      outcomeGap E A = ∑ i, max 0 (hA.eigenvalues i) := by
  let U : Matrix n n ℂ := ↑hA.eigenvectorUnitary
  let d : n → ℂ := fun i => if 0 < hA.eigenvalues i then 1 else 0
  let D : Matrix n n ℂ := diagonal d
  have hleft : star U * U = 1 := unitary.coe_star_mul_self _
  have hright : U * star U = 1 := unitary.coe_mul_star_self _
  have hpos : D.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    dsimp [d]
    split <;> simp
  have hcomp : (1 - D).PosSemidef := by
    have heq : (1 - D) = diagonal (fun i => 1 - d i) := by
      ext i j
      by_cases h : i = j <;> simp [D, h]
    rw [heq]
    apply Matrix.PosSemidef.diagonal
    intro i
    dsimp [d]
    split <;> simp
  refine ⟨U * D * star U, ⟨hpos.mul_mul_conjTranspose_same U, ?_⟩, ?_⟩
  · have hh : 1 - U * D * star U = U * (1 - D) * star U := by
      rw [Matrix.mul_sub, Matrix.sub_mul, mul_one, hright]
    rw [hh]
    exact hcomp.mul_mul_conjTranspose_same U
  · rw [gap_in_eigenbasis hA]
    have hh : star U * (U * D * star U) * U = D := by
      rw [← Matrix.mul_assoc (star U) (U * D) (star U),
        ← Matrix.mul_assoc (star U) U D, hleft, one_mul, Matrix.mul_assoc, hleft, mul_one]
    change (∑ i, ((star U * (U * D * star U) * U) i i).re * hA.eigenvalues i) = _
    rw [hh]
    apply Finset.sum_congr rfl
    intro i _
    simp only [D, Matrix.diagonal_apply_eq, d]
    by_cases h : 0 < hA.eigenvalues i
    · simp [h, max_eq_right h.le]
    · simp [h, max_eq_left (le_of_not_gt h)]

private theorem positiveSum_eq_half_traceNorm {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (htr : A.trace = 0) :
    (∑ i, max 0 (hA.eigenvalues i)) = hermitianTraceNorm hA / 2 := by
  have hsum : ∑ i, hA.eigenvalues i = 0 := by
    have h := congrArg Complex.re (hA.trace_eq_sum_eigenvalues.symm.trans htr)
    simpa using h
  have hterm (i : n) :
      2 * max 0 (hA.eigenvalues i) = |hA.eigenvalues i| + hA.eigenvalues i := by
    by_cases h : 0 ≤ hA.eigenvalues i
    · rw [max_eq_right h, abs_of_nonneg h]
      ring
    · rw [max_eq_left (le_of_not_ge h), abs_of_nonpos (le_of_not_ge h)]
      ring
  have hsum' := Finset.sum_congr (rfl : (Finset.univ : Finset n) = Finset.univ)
    (fun i _ => hterm i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum, add_zero] at hsum'
  unfold hermitianTraceNorm
  linarith

/-- For two density matrices, half the Hermitian trace norm of their difference is the
optimal signed probability gap. Positivity and trace one are imposed on both inputs. -/
theorem density_outcomeGap_isGreatest {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (tρ : ρ.trace = 1) (tσ : σ.trace = 1) :
    IsGreatest {r : ℝ | ∃ E : Matrix n n ℂ, IsEffect E ∧ r = outcomeGap E (ρ - σ)}
      (hermitianTraceNorm (hρ.isHermitian.sub hσ.isHermitian) / 2) := by
  let h : (ρ - σ).IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  have hz : (ρ - σ).trace = 0 := by rw [Matrix.trace_sub, tρ, tσ, sub_self]
  have hsum := positiveSum_eq_half_traceNorm h hz
  constructor
  · obtain ⟨E, hE, hEq⟩ := exists_effect_gap_eq_positiveSum h
    exact ⟨E, hE, (hEq.trans hsum).symm⟩
  · rintro r ⟨E, hE, rfl⟩
    exact (outcomeGap_le_positiveSum h hE).trans_eq hsum

/-- A finite list of Kraus operators with the trace-preserving normalization. -/
structure KrausChannel (n : Type*) [Fintype n] [DecidableEq n] where
  count : ℕ
  operator : Fin count → Matrix n n ℂ
  complete : (∑ j, star (operator j) * operator j) = 1

/-- The density matrix subtype uses genuine positivity and trace normalization. -/
abbrev DensityMatrix (n : Type*) [Fintype n] :=
  {A : Matrix n n ℂ // A.PosSemidef ∧ A.trace = 1}

omit [DecidableEq n] in
private theorem posSemidef_sum {ι : Type*} (s : Finset ι)
    (A : ι → Matrix n n ℂ) (h : ∀ i, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero (n := n) (R := ℂ))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

/-- Apply the channel, including proof that its output is a density matrix. -/
noncomputable def KrausChannel.run (C : KrausChannel n) (ρ : DensityMatrix n) : DensityMatrix n := by
  refine ⟨∑ j, C.operator j * ρ.val * star (C.operator j), ?_, ?_⟩
  · apply posSemidef_sum
    intro j
    exact ρ.property.1.mul_mul_conjTranspose_same (C.operator j)
  · rw [Matrix.trace_sum]
    calc
      (∑ j, (C.operator j * ρ.val * star (C.operator j)).trace) =
          ∑ j, ((star (C.operator j) * C.operator j) * ρ.val).trace := by
        apply Finset.sum_congr rfl
        intro j _
        exact Matrix.trace_mul_cycle _ _ _
      _ = 1 := by
        rw [← Matrix.trace_sum, ← Matrix.sum_mul, C.complete, one_mul, ρ.property.2]

/-- The finite ancilla extension is constructed by tensoring the Kraus operators with
the ancilla identity. -/
noncomputable def KrausChannel.withAncilla (C : KrausChannel n) (k : ℕ) :
    KrausChannel (Fin k × n) where
  count := C.count
  operator j := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ C.operator j
  complete := by
    let A : Matrix (Fin k) (Fin k) ℂ := 1
    change (∑ j, star (A ⊗ₖ C.operator j) * (A ⊗ₖ C.operator j)) = 1
    simp only [star_eq_conjTranspose, conjTranspose_kronecker, A, conjTranspose_one]
    simp_rw [← Matrix.mul_kronecker_mul, one_mul, ← Matrix.star_eq_conjTranspose]
    change (∑ j, (Matrix.kroneckerBilinear (R := ℂ) A) (star (C.operator j) * C.operator j)) = 1
    rw [← map_sum, C.complete]
    exact Matrix.one_kronecker_one

/-- With a fixed ancillary input, the best detector achieves half the trace norm of
the two channel outputs' difference. The channels have finite Kraus presentations. -/
theorem kraus_ancilla_outcomeGap_isGreatest (C D : KrausChannel n) (k : ℕ)
    (ρ : DensityMatrix (Fin k × n)) :
    let A := (C.withAncilla k).run ρ
    let B := (D.withAncilla k).run ρ
    IsGreatest {r : ℝ | ∃ E : Matrix (Fin k × n) (Fin k × n) ℂ,
      IsEffect E ∧ r = outcomeGap E (A.val - B.val)}
      (hermitianTraceNorm (A.property.1.isHermitian.sub B.property.1.isHermitian) / 2) :=
  density_outcomeGap_isGreatest
    ((C.withAncilla k).run ρ).property.1 ((D.withAncilla k).run ρ).property.1
    ((C.withAncilla k).run ρ).property.2 ((D.withAncilla k).run ρ).property.2

private theorem density_probability_nonneg {E : Matrix n n ℂ} (hE : IsEffect E)
    (ρ : DensityMatrix n) : 0 ≤ outcomeGap E ρ.val := by
  let h := ρ.property.1.isHermitian
  let U : Matrix n n ℂ := ↑h.eigenvectorUnitary
  have hP : (star U * E * U).PosSemidef := hE.1.conjTranspose_mul_mul_same U
  rw [gap_in_eigenbasis h]
  apply Finset.sum_nonneg
  intro i _
  have hd : 0 ≤ ((star U * E * U) i i).re := by
    simpa only [mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct, one_mul,
      col_apply] using hP.re_dotProduct_nonneg (Pi.single i 1)
  exact mul_nonneg hd (ρ.property.1.eigenvalues_nonneg i)

private theorem density_probability_le_one {E : Matrix n n ℂ} (hE : IsEffect E)
    (ρ : DensityMatrix n) : outcomeGap E ρ.val ≤ 1 := by
  let h := ρ.property.1.isHermitian
  calc
    outcomeGap E ρ.val ≤ ∑ i, max 0 (h.eigenvalues i) := outcomeGap_le_positiveSum h hE
    _ = ∑ i, h.eigenvalues i := by
      apply Finset.sum_congr rfl
      intro i _
      exact max_eq_right (ρ.property.1.eigenvalues_nonneg i)
    _ = 1 := by
      have hsum := congrArg Complex.re (h.trace_eq_sum_eigenvalues.symm.trans ρ.property.2)
      simpa using hsum

/-- Achievable signed probability gaps over finite ancillary spaces and effects.
Zero is included to handle an empty input index type uniformly. -/
def krausProbabilityGaps (C D : KrausChannel n) : Set ℝ :=
  {r | r = 0 ∨ ∃ (k : ℕ) (ρ : DensityMatrix (Fin k × n))
      (E : Matrix (Fin k × n) (Fin k × n) ℂ), IsEffect E ∧
      r = outcomeGap E (((C.withAncilla k).run ρ).val - ((D.withAncilla k).run ρ).val)}

/-- Achievable half trace norms over finite ancillary spaces and density inputs. -/
def krausTraceDistances (C D : KrausChannel n) : Set ℝ :=
  {r | r = 0 ∨ ∃ (k : ℕ) (ρ : DensityMatrix (Fin k × n)),
      r = hermitianTraceNorm
        (((C.withAncilla k).run ρ).property.1.isHermitian.sub
         ((D.withAncilla k).run ρ).property.1.isHermitian) / 2}

private theorem probabilityGaps_bddAbove (C D : KrausChannel n) :
    BddAbove (krausProbabilityGaps C D) := by
  refine ⟨1, ?_⟩
  rintro r (rfl | ⟨k, ρ, E, hE, rfl⟩)
  · norm_num
  · let A := (C.withAncilla k).run ρ
    let B := (D.withAncilla k).run ρ
    calc
      outcomeGap E (A.val - B.val) = outcomeGap E A.val - outcomeGap E B.val := by
        simp [outcomeGap, Matrix.mul_sub]
      _ ≤ outcomeGap E A.val := sub_le_self _ (density_probability_nonneg hE B)
      _ ≤ 1 := density_probability_le_one hE A

private theorem traceDistances_subset_probabilityGaps (C D : KrausChannel n) :
    krausTraceDistances C D ⊆ krausProbabilityGaps C D := by
  rintro r (h | ⟨k, ρ, rfl⟩)
  · exact Or.inl h
  · obtain ⟨E, hE, h⟩ := (kraus_ancilla_outcomeGap_isGreatest C D k ρ).1
    exact Or.inr ⟨k, ρ, E, hE, h⟩

/-- The ancilla-assisted operational probability-gap supremum equals the supremum
of the output states' half trace norms over the same inputs. -/
theorem kraus_operationalSup_eq_traceDistanceSup (C D : KrausChannel n) :
    sSup (krausProbabilityGaps C D) = sSup (krausTraceDistances C D) := by
  have hprob := probabilityGaps_bddAbove C D
  have hsub := traceDistances_subset_probabilityGaps C D
  have htrace : BddAbove (krausTraceDistances C D) := hprob.mono hsub
  apply le_antisymm
  · apply csSup_le (s := krausProbabilityGaps C D) ⟨0, Or.inl rfl⟩
    rintro r (rfl | ⟨k, ρ, E, hE, rfl⟩)
    · exact le_csSup htrace (Or.inl rfl)
    · refine ((kraus_ancilla_outcomeGap_isGreatest C D k ρ).2 ?_).trans
        (le_csSup htrace (Or.inr ⟨k, ρ, rfl⟩))
      exact ⟨E, hE, rfl⟩
  · apply csSup_le (s := krausTraceDistances C D) ⟨0, Or.inl rfl⟩
    intro r hr
    exact le_csSup hprob (hsub hr)

end FixedMarginal
