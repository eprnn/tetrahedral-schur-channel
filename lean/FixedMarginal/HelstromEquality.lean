import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import FixedMarginal.ChannelDistance
import FixedMarginal.TraceDual

/-! Equality in the Hermitian trace-norm variational bound. -/

open Matrix
open scoped BigOperators ComplexOrder Matrix

namespace FixedMarginal

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem diagonal_nonneg {M : Matrix n n ℂ} (hM : M.PosSemidef) (i : n) :
    0 ≤ M i i := by
  simpa only [mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct, one_mul,
    col_apply] using hM.2 (Pi.single i 1)

private theorem column_zero_of_diagonal_zero {M : Matrix n n ℂ} (hM : M.PosSemidef)
    {i : n} (hi : (M i i).re = 0) (j : n) : M j i = 0 := by
  have hdiag : M i i = 0 :=
    Complex.ext (by simpa using hi) (by simpa using (Complex.nonneg_iff.mp (diagonal_nonneg hM i)).2.symm)
  have hvec := (hM.dotProduct_mulVec_zero_iff (Pi.single i 1)).mp (by
    simp only [mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct, one_mul,
      col_apply, hdiag])
  simpa only [mulVec_single_one, col_apply, Pi.zero_apply] using congrFun hvec j

/-- If an effect attains the signed trace-norm bound, it commutes with the input.
This includes effects with arbitrary action on the kernel. -/
theorem effect_commutes_of_traceNorm_eq {X E : Matrix n n ℂ} (hX : X.IsHermitian)
    (hE : IsEffect E)
    (hEq : hermitianTraceNorm hX = outcomeGap ((2 : ℂ) • E - 1) X) :
    E * X = X * E := by
  let U : Matrix n n ℂ := ↑hX.eigenvectorUnitary
  let d : n → ℝ := hX.eigenvalues
  let D : Matrix n n ℂ := diagonal (fun i => (d i : ℂ))
  let T : Matrix n n ℂ := star U * E * U
  have hleft : star U * U = 1 := unitary.coe_star_mul_self _
  have hright : U * star U = 1 := unitary.coe_mul_star_self _
  have hSpec : X = U * D * star U := hX.spectral_theorem
  have hT : T.PosSemidef := hE.1.conjTranspose_mul_mul_same U
  have hcomp : (1 - T).PosSemidef := by
    have h := hE.2.conjTranspose_mul_mul_same U
    simp only [Matrix.mul_sub, Matrix.sub_mul, mul_one] at h
    simpa only [← Matrix.star_eq_conjTranspose, hleft, T] using h
  have hgap (A : Matrix n n ℂ) :
      outcomeGap A X = ∑ i, ((star U * A * U) i i).re * d i := by
    unfold outcomeGap
    calc
      (A * X).trace.re = (A * (U * D * star U)).trace.re :=
        congrArg (fun M => (A * M).trace.re) hSpec
      _ = ∑ i, ((star U * A * U) i i).re * d i := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        simp [Matrix.trace, D, Matrix.mul_diagonal, ← Matrix.mul_assoc]
  have hchange : star U * ((2 : ℂ) • E - 1) * U = (2 : ℂ) • T - 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hleft]
  have hsum :
      (∑ i, (|d i| - (2 * (T i i).re - 1) * d i)) = 0 := by
    rw [hgap, hchange] at hEq
    unfold hermitianTraceNorm at hEq
    rw [Finset.sum_sub_distrib]
    simpa [d, Complex.mul_re] using sub_eq_zero.mpr hEq
  have hlo (i : n) : 0 ≤ (T i i).re :=
    (Complex.nonneg_iff.mp (diagonal_nonneg hT i)).1
  have hhi (i : n) : (T i i).re ≤ 1 := by
    have h := (Complex.nonneg_iff.mp (diagonal_nonneg hcomp i)).1
    simpa [sub_nonneg] using h
  have hnonneg (i : n) : 0 ≤ |d i| - (2 * (T i i).re - 1) * d i := by
    by_cases hi : 0 ≤ d i
    · rw [abs_of_nonneg hi]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hhi i)) hi]
    · have hj := le_of_not_ge hi
      rw [abs_of_nonpos hj]
      nlinarith [mul_nonneg (hlo i) (neg_nonneg.mpr hj)]
  have heq (i : n) : |d i| - (2 * (T i i).re - 1) * d i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp hsum i (Finset.mem_univ i)
  have col_off (i j : n) (hij : j ≠ i) (hi : d i ≠ 0) : T j i = 0 := by
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · have hh := heq i
      rw [abs_of_nonpos hneg.le] at hh
      have hd : (T i i).re = 0 := by
        have he : (T i i).re * d i = 0 := by nlinarith
        exact (mul_eq_zero.mp he).resolve_right hi
      exact column_zero_of_diagonal_zero hT hd j
    · have hh := heq i
      rw [abs_of_nonneg hpos.le] at hh
      have hd : (1 - (T i i).re) * d i = 0 := by nlinarith
      have hd' : ((1 - T) i i).re = 0 := by
        simpa using (mul_eq_zero.mp hd).resolve_right hi
      simpa [hij, Ne.symm hij] using column_zero_of_diagonal_zero hcomp hd' j
  have hTD : T * D = D * T := by
    ext i j
    simp only [D, mul_diagonal, diagonal_mul]
    by_cases hij : i = j
    · subst j
      exact mul_comm _ _
    by_cases hj : d j = 0
    · by_cases hi : d i = 0
      · simp [hi, hj]
      · have hzero : T i j = 0 := by
          have hh := congrFun (congrFun hT.isHermitian.eq i) j
          simpa [Matrix.conjTranspose_apply, col_off i j (Ne.symm hij) hi] using hh.symm
        simp [hzero]
    · simp [col_off j i hij hj]
  have hEU : E * U = U * T := by
    simp only [T, ← Matrix.mul_assoc, hright, one_mul]
  have hUE : star U * E = T * star U := by
    change star U * E = (star U * E * U) * star U
    rw [Matrix.mul_assoc (star U * E), hright, mul_one]
  calc
    E * X = (E * U) * D * star U := by
      rw [hSpec]
      simp only [Matrix.mul_assoc]
    _ = U * (T * D) * star U := by
      rw [hEU]
      simp only [Matrix.mul_assoc]
    _ = U * (D * T) * star U := by rw [hTD]
    _ = X * E := by
      rw [hSpec]
      simp only [Matrix.mul_assoc, hUE]

/-- The Hermitian-projector equality case of the trace-norm witness. -/
theorem projector_commutes_of_traceNorm_eq {X P : Matrix n n ℂ}
    (hX : X.IsHermitian) (hP : Pᴴ = P) (hPP : P * P = P)
    (hEq : hermitianTraceNorm hX = outcomeGap ((2 : ℂ) • P - 1) X) :
    P * X = X * P := by
  have hPpos : P.PosSemidef := by
    simpa only [hP, hPP] using Matrix.posSemidef_self_mul_conjTranspose P
  have hQ : (1 - P)ᴴ = 1 - P := by simp [hP]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, hPP]
    abel
  have hQpos : (1 - P).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (1 - P)
    rwa [hQ, hQQ] at h
  exact effect_commutes_of_traceNorm_eq hX ⟨hPpos, hQpos⟩ hEq

/-- The spectral sign of a Hermitian matrix witnesses the lower bound
for the variational nuclear norm. The sign at zero is chosen to be one. -/
theorem hermitianTraceNorm_le_nuclearNorm {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    hermitianTraceNorm hX ≤ TraceDual.nuclearNorm X := by
  let U : Matrix n n ℂ := ↑hX.eigenvectorUnitary
  let d : n → ℝ := hX.eigenvalues
  let D : Matrix n n ℂ := diagonal (fun i => (d i : ℂ))
  let s : n → ℂ := fun i => if 0 ≤ d i then 1 else -1
  let S : Matrix n n ℂ := diagonal s
  let Y : Matrix n n ℂ := U * S * star U
  have hleft : star U * U = 1 := unitary.coe_star_mul_self _
  have hright : U * star U = 1 := unitary.coe_mul_star_self _
  have hSstar : star S = S := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : 0 ≤ d i <;> simp [S, s, hi]
    · simp [S, hij, Ne.symm hij]
  have hSS : S * S = 1 := by
    change diagonal s * diagonal s = 1
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : 0 ≤ d i <;> simp [s, hi]
    · simp [hij]
  have hYstar : star Y = Y := by
    simp only [Y, Matrix.star_mul, star_star, hSstar, Matrix.mul_assoc]
  have hYmul (A : Matrix n n ℂ) :
      Y * (U * A * star U) = U * (S * A) * star U := by
    simp only [Y, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hleft, one_mul]
  have hYY : Y * Y = 1 := by
    change Y * (U * S * star U) = 1
    rw [hYmul, hSS, mul_one, hright]
  have hY : TraceDual.IsContraction Y := by
    unfold TraceDual.IsContraction
    rw [← Matrix.star_eq_conjTranspose, hYstar, hYY, sub_self]
    exact Matrix.PosSemidef.zero
  have hSpec : X = U * D * star U := hX.spectral_theorem
  have hPair : TraceDual.tracePair Y X = hermitianTraceNorm hX := by
    unfold TraceDual.tracePair
    rw [← Matrix.star_eq_conjTranspose, hYstar]
    have hSpectralPair := congrArg (fun M : Matrix n n ℂ => (Y * M).trace.re) hSpec
    change (Y * X).trace.re = (Y * (U * D * star U)).trace.re at hSpectralPair
    rw [hSpectralPair, hYmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hleft, one_mul]
    unfold hermitianTraceNorm
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum, S, D, diagonal_mul_diagonal,
      diagonal_apply_eq]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ d i
    · simp [s, hi, abs_of_nonneg hi, d]
    · simp [s, hi, abs_of_nonpos (le_of_not_ge hi), d]
  exact hPair ▸ TraceDual.tracePair_le_nuclearNorm hY

/-- An effect's signed pairing cannot exceed the spectral trace norm. -/
theorem signed_outcomeGap_le_hermitianTraceNorm {X E : Matrix n n ℂ}
    (hX : X.IsHermitian) (hE : IsEffect E) :
    outcomeGap ((2 : ℂ) • E - 1) X ≤ hermitianTraceNorm hX := by
  have htrace : X.trace.re = ∑ i, hX.eigenvalues i := by
    simpa using congrArg Complex.re hX.trace_eq_sum_eigenvalues
  have hgap : outcomeGap ((2 : ℂ) • E - 1) X = 2 * outcomeGap E X - X.trace.re := by
    simp [outcomeGap, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.mul_re]
  have hid : (∑ i, (2 * max 0 (hX.eigenvalues i) - hX.eigenvalues i)) =
      hermitianTraceNorm hX := by
    unfold hermitianTraceNorm
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ hX.eigenvalues i
    · rw [max_eq_right hi, abs_of_nonneg hi]
      ring
    · have h := le_of_not_ge hi
      rw [max_eq_left h, abs_of_nonpos h]
      ring
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hid
  rw [hgap, htrace, ← hid]
  linarith only [outcomeGap_le_positiveSum hX hE]

/-- Variational nuclear-norm equality implies that the effect commutes with the input. -/
theorem effect_commutes_of_nuclearNorm_eq {X E : Matrix n n ℂ}
    (hX : X.IsHermitian) (hE : IsEffect E)
    (hEq : TraceDual.nuclearNorm X = outcomeGap ((2 : ℂ) • E - 1) X) :
    E * X = X * E := by
  apply effect_commutes_of_traceNorm_eq hX hE
  exact le_antisymm (hEq ▸ hermitianTraceNorm_le_nuclearNorm hX)
    (signed_outcomeGap_le_hermitianTraceNorm hX hE)

/-- Variational nuclear-norm equality implies commutation with a Hermitian projector. -/
theorem projector_commutes_of_nuclearNorm_eq {X P : Matrix n n ℂ}
    (hX : X.IsHermitian) (hP : Pᴴ = P) (hPP : P * P = P)
    (hEq : TraceDual.nuclearNorm X = outcomeGap ((2 : ℂ) • P - 1) X) :
    P * X = X * P := by
  have hPpos : P.PosSemidef := by
    simpa only [hP, hPP] using Matrix.posSemidef_self_mul_conjTranspose P
  have hQ : (1 - P)ᴴ = 1 - P := by simp [hP]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, hPP]
    abel
  have hQpos : (1 - P).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (1 - P)
    rwa [hQ, hQQ] at h
  exact effect_commutes_of_nuclearNorm_eq hX ⟨hPpos, hQpos⟩ hEq

end FixedMarginal
