import FixedMarginal.Tetrahedron
import FixedMarginal.UniquePhases
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange

/-! Exact finite reduction for cubical phase arrays whose every line
is proportional to a maximizing tetrahedral ray. -/

namespace FixedMarginal.SaturatedCube

open Matrix
open scoped BigOperators Matrix

abbrev Four := Fin 4
abbrev Face := Four → Four → Four
abbrev Cube := Four → Four → Four → Four

/-- Exponents of the four normalized maximizing rays, indexed by column. -/
def ray : Four → Four → Four :=
  ![![0, 0, 0, 0], ![0, 0, 3, 1], ![0, 1, 0, 3], ![0, 3, 1, 0]]

def Line (v : Four → Four) : Prop := ∃ t : Four, ∀ x, v x = v 0 + ray t x
instance (v : Four → Four) : Decidable (Line v) :=
  inferInstanceAs (Decidable (∃ t : Four, ∀ x, v x = v 0 + ray t x))

def FaceGood (f : Face) : Prop :=
  (∀ i, Line (f i)) ∧ ∀ j, Line (fun i => f i j)
instance (f : Face) : Decidable (FaceGood f) :=
  inferInstanceAs (Decidable ((∀ i, Line (f i)) ∧ ∀ j, Line (fun i => f i j)))

def CubeGood (c : Cube) : Prop :=
  (∀ j k, Line (fun i => c i j k)) ∧
  (∀ i k, Line (fun j => c i j k)) ∧ ∀ i j, Line (c i j)
instance (c : Cube) : Decidable (CubeGood c) :=
  inferInstanceAs (Decidable ((∀ j k, Line (fun i => c i j k)) ∧
    (∀ i k, Line (fun j => c i j k)) ∧ ∀ i j, Line (c i j)))

theorem ray_zero (t : Four) : ray t 0 = 0 := by fin_cases t <;> rfl

/-- A tag for the top row and one for each column reconstructs a normalized face. -/
def faceFrom (t : Four) (u : Four → Four) : Face :=
  fun i j => ray t j + ray (u j) i

theorem faceFrom_complete (f : Face) (h : FaceGood f) (h0 : f 0 0 = 0) :
    ∃ t u, f = faceFrom t u := by
  obtain ⟨t, ht⟩ := h.1 0
  choose u hu using h.2
  refine ⟨t, u, ?_⟩
  funext i j
  change ∀ j i, f i j = f 0 j + ray (u j) i at hu
  rw [hu j i, ht j, h0, zero_add]
  rfl

/-- Tags for all 28 normalized saturated faces. The first entry is the
top-row tag, followed by the four column tags. -/
def faceTags : Fin 28 → Fin 5 → Four :=
  ![![0,0,0,0,0], ![0,1,1,1,1], ![0,2,2,2,2], ![0,3,3,3,3],
    ![1,0,0,0,0], ![1,1,1,1,1], ![1,2,2,2,2], ![1,3,3,3,3],
    ![2,0,0,0,0], ![2,1,1,1,1], ![2,2,2,2,2], ![2,3,3,3,3],
    ![3,0,0,0,0], ![3,1,1,1,1], ![3,2,2,2,2], ![3,3,3,3,3],
    ![0,0,1,3,2], ![0,0,2,1,3], ![0,0,3,2,1],
    ![1,1,0,2,3], ![1,2,0,3,1], ![1,3,0,1,2],
    ![2,1,3,0,2], ![2,2,1,0,3], ![2,3,2,0,1],
    ![3,1,2,3,0], ![3,2,3,1,0], ![3,3,1,2,0]]

def listedFace (f : Fin 28) : Face :=
  faceFrom (faceTags f 0) (fun i => faceTags f i.succ)

private def tagVector (a b c d : Four) : Four → Four := ![a,b,c,d]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem face_certificate :
    ∀ t a b c d : Four, FaceGood (faceFrom t (tagVector a b c d)) →
      ∃ f : Fin 28, ∀ i j, faceFrom t (tagVector a b c d) i j = listedFace f i j := by
  decide

theorem listedFace_complete (f : Face) (h : FaceGood f) (h0 : f 0 0 = 0) :
    ∃ j : Fin 28, f = listedFace j := by
  obtain ⟨t, u, rfl⟩ := faceFrom_complete f h h0
  have hu : u = tagVector (u 0) (u 1) (u 2) (u 3) := by
    funext i
    fin_cases i <;> rfl
  rw [hu] at h ⊢
  obtain ⟨j,hj⟩ := face_certificate t (u 0) (u 1) (u 2) (u 3) h
  exact ⟨j, funext fun i => funext (hj i)⟩

/-- Positions 1 and 2 distinguish the four normalized rays. -/
def decodeTag (x y : Four) : Four :=
  if x = 1 then 2 else if x = 3 then 3 else if y = 3 then 1 else 0

theorem decodeTag_ray : ∀ t, decodeTag (ray t 1) (ray t 2) = t := by decide

def cubeFrom (t : Four) (f₀ f₁ f₂ : Face) : Cube := fun i j k =>
  let x := f₀ j k
  let y := ray t 1 + f₁ j k
  let z := ray t 2 + f₂ j k
  if i = 0 then x else if i = 1 then y else if i = 2 then z
  else x + ray (decodeTag (y-x) (z-x)) 3

private theorem shiftLine (v : Four → Four) (h : Line v) (s : Four) :
    Line (fun i => v i - s) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, fun i => ?_⟩
  simp only [ht i]
  abel

/-- Every normalized cube is among the four choices of origin-line tag and
the three listed slices. The last slice is algebraically reconstructed. -/
theorem cubeFrom_complete (c : Cube) (hc : CubeGood c) (h0 : c 0 0 0 = 0) :
    ∃ (t : Four) (f₀ f₁ f₂ : Fin 28),
      c = cubeFrom t (listedFace f₀) (listedFace f₁) (listedFace f₂) := by
  obtain ⟨t, ht⟩ := hc.1 0 0
  let f := fun i j k => c i j k - c i 0 0
  have hf (i : Four) : FaceGood (f i) := by
    exact ⟨fun j => shiftLine _ (hc.2.2 i j) _, fun k => shiftLine _ (hc.2.1 i k) _⟩
  have h0f (i : Four) : f i 0 0 = 0 := by simp [f]
  obtain ⟨f₀, h₀⟩ := listedFace_complete (f 0) (hf 0) (h0f 0)
  obtain ⟨f₁, h₁⟩ := listedFace_complete (f 1) (hf 1) (h0f 1)
  obtain ⟨f₂, h₂⟩ := listedFace_complete (f 2) (hf 2) (h0f 2)
  refine ⟨t, f₀, f₁, f₂, ?_⟩
  funext i j k
  have hA : listedFace f₀ j k = c 0 j k := by rw [← h₀]; simp [f, h0]
  have hB : ray t 1 + listedFace f₁ j k = c 1 j k := by
    rw [← h₁]
    simp [f, ht 1, h0]
  have hC : ray t 2 + listedFace f₂ j k = c 2 j k := by
    rw [← h₂]
    simp [f, ht 2, h0]
  simp only [cubeFrom, hA, hB, hC]
  fin_cases i
  · rfl
  · rfl
  · rfl
  · obtain ⟨a, ha⟩ := hc.1 j k
    change ∀ i, c i j k = c 0 j k + ray a i at ha
    change c 3 j k = c 0 j k + ray (decodeTag (c 1 j k - c 0 j k) (c 2 j k - c 0 j k)) 3
    rw [ha 1, ha 2, ha 3]
    have h (b d : Four) : b + d - b = d := by abel
    simp only [h, decodeTag_ray]

end FixedMarginal.SaturatedCube

namespace FixedMarginal.SaturatedCube

private abbrev GI := Int × Int
private def gzero : GI := (0, 0)
private def gadd (x y : GI) : GI := (x.1 + y.1, x.2 + y.2)
private def gmul (x y : GI) : GI := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def gconj (x : GI) : GI := (x.1, -x.2)
private def gsum : {n : ℕ} → (Fin n → GI) → GI
  | 0, _ => gzero
  | _ + 1, f => gadd (f 0) (gsum (fun i => f i.succ))

private def gphase : Four → GI := ![(1, 0), (0, 1), (-1, 0), (0, -1)]
private def ga : Four → Four → GI :=
  ![![gzero, (1,0), (1,0), (1,0)],
    ![(1,0), gzero, (0,1), (0,-1)],
    ![(1,0), (0,-1), gzero, (0,1)],
    ![(1,0), (0,1), (0,-1), gzero]]

private abbrev GTable := Four → Four → Four → GI
private def gaxis₁ (z : GTable) : GTable := fun i j k => gsum (fun x => gmul (ga i x) (z x j k))
private def gaxis₂ (z : GTable) : GTable := fun i j k => gsum (fun x => gmul (ga j x) (z i x k))
private def gaxis₃ (z : GTable) : GTable := fun i j k => gsum (fun x => gmul (ga k x) (z i j x))
private def ginner (z w : GTable) : Int :=
  (gsum fun i => gsum fun j => gsum fun k => gmul (gconj (z i j k)) (w i j k)).1

/-- Real Gaussian-integer quadratic forms for the two-site moments. -/
def pairMoments (c : Cube) : Int × Int × Int :=
  let z : GTable := fun i j k => gphase (c i j k)
  (ginner z (gaxis₁ (gaxis₂ z)), ginner z (gaxis₁ (gaxis₃ z)),
   ginner z (gaxis₂ (gaxis₃ z)))

/-- Real Gaussian-integer quadratic form for the three-site moment. -/
def tripleMoment (c : Cube) : Int :=
  let z : GTable := fun i j k => gphase (c i j k)
  ginner z (gaxis₁ (gaxis₂ (gaxis₃ z)))

private def QuickPair (v : Four → Four) : Prop :=
  let a := v 1 - v 0
  let b := v 2 - v 0
  let t := decodeTag a b
  a = ray t 1 ∧ b = ray t 2

private instance (v : Four → Four) : Decidable (QuickPair v) := by
  unfold QuickPair
  infer_instance

private theorem pair_of_line {v : Four → Four} (h : Line v) : QuickPair v := by
  obtain ⟨t, ht⟩ := h
  have hdiff (i : Four) : v i - v 0 = ray t i := by rw [ht i]; abel
  simp [QuickPair, hdiff, decodeTag_ray]

private theorem ray_one_ne_two : ∀ t : Four, ray t 1 ≠ 2 := by decide

/-- A supporting functional on the real pair and triple moments. -/
def SaturatedMomentInequality (c : Cube) : Prop :=
  let e := pairMoments c
  0 ≤ 3 * tripleMoment c - 2 * (e.1 + e.2.1 + e.2.2) + 216

private instance (c : Cube) : Decidable (SaturatedMomentInequality c) := by
  unfold SaturatedMomentInequality
  infer_instance

-- The literal holds the 28 faces, at two bits per cell. Its
-- correspondence with the mathematical face generator is checked below.
private def faceBits : Fin 28 → Nat :=
  ![0x0, 0x55ff0000, 0xff005500, 0x55ff00, 0x70707070, 0x852f7070, 0x2f708570,
    0x70852f70, 0xc4c4c4c4, 0x19b3c4c4, 0xb3c419c4, 0xc419b3c4, 0x1c1c1c1c, 0x61cb1c1c,
    0xcb1c611c, 0x1c61cb1c, 0xc41c7000, 0x1c70c400, 0x70c41c00, 0x61b30070, 0xb3006170,
    0x61b370, 0x85cb00c4, 0xcb0085c4, 0x85cbc4, 0x192f001c, 0x2f00191c, 0x192f1c]

private def cellPower : Four → Four → Nat :=
  ![![1, 4, 16, 64],
    ![256, 1024, 4096, 16384],
    ![65536, 262144, 1048576, 4194304],
    ![16777216, 67108864, 268435456, 1073741824]]

private def packedFace (f : Fin 28) (i j : Four) : Four :=
  ⟨(faceBits f / cellPower i j) % 4, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem packedFace_correct : ∀ f i j, packedFace f i j = listedFace f i j := by
  decide +kernel

private theorem packedFace_eq (f : Fin 28) : packedFace f = listedFace f :=
  funext fun i => funext (packedFace_correct f i)

private def listedCube (t : Four) (i j k : Fin 28) : Cube :=
  cubeFrom t (packedFace i) (packedFace j) (packedFace k)

private def allFin (n : Nat) (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

private theorem allFin_eq_true {n : Nat} {p : Fin n → Bool} :
    allFin n p = true ↔ ∀ i, p i = true := by
  simp [allFin, List.all_eq_true, List.mem_finRange]

private def firstPairTest (t : Four) (i j : Fin 28) : Bool :=
  allFin 4 fun x => allFin 4 fun y =>
    decide ((ray t 1 + packedFace j x y) - packedFace i x y ≠ 2)

private def secondPairTest (c : Cube) : Bool :=
  allFin 4 fun x => allFin 4 fun y => decide (QuickPair (fun r => c r x y))

private def exhaustiveTest (t : Four) (i : Fin 28) : Bool :=
  allFin 28 fun j => if firstPairTest t i j then
    allFin 28 fun k => if secondPairTest (listedCube t i j k) then
      decide (SaturatedMomentInequality (listedCube t i j k)) else true
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exhaustiveTest_true (t : Four) (i : Fin 28) : exhaustiveTest t i = true := by
  fin_cases t <;> fin_cases i <;> decide +kernel

private theorem cube_certificate (t : Four) (i j k : Fin 28)
    (hfirst : ∀ x y, (ray t 1 + packedFace j x y) - packedFace i x y ≠ 2)
    (hsecond : ∀ x y, QuickPair (fun r => listedCube t i j k r x y)) :
    SaturatedMomentInequality (listedCube t i j k) := by
  have hf : firstPairTest t i j = true := by
    unfold firstPairTest
    simp only [allFin_eq_true, decide_eq_true_eq]
    exact hfirst
  have hs : secondPairTest (listedCube t i j k) = true := by
    unfold secondPairTest
    simp only [allFin_eq_true, decide_eq_true_eq]
    exact hsecond
  have h := allFin_eq_true.mp (exhaustiveTest_true t i) j
  simp only [hf, if_true] at h
  have h := allFin_eq_true.mp h k
  simp only [hs, if_true, decide_eq_true_eq] at h
  exact h

/-- Every saturated flat cube, once normalized by its origin, obeys the
same exact symmetric mixed-moment inequality. -/
theorem saturated_moment_inequality (c : Cube) (hc : CubeGood c) (h0 : c 0 0 0 = 0) :
    SaturatedMomentInequality c := by
  obtain ⟨t, i, j, k, h⟩ := cubeFrom_complete c hc h0
  have hc' : c = listedCube t i j k := by simpa only [listedCube, packedFace_eq] using h
  rw [hc'] at hc ⊢
  have hfirst (x y : Four) : (ray t 1 + packedFace j x y) - packedFace i x y ≠ 2 := by
    obtain ⟨a, ha⟩ := hc.1 x y
    have ha' : listedCube t i j k 1 x y = listedCube t i j k 0 x y + ray a 1 := ha 1
    change ray t 1 + packedFace j x y = packedFace i x y + ray a 1 at ha'
    rw [ha']
    have hh (b d : Four) : b + d - b = d := by abel
    rw [hh]
    exact ray_one_ne_two a
  exact cube_certificate t i j k hfirst (fun x y => pair_of_line (hc.1 x y))

end FixedMarginal.SaturatedCube

namespace FixedMarginal.SaturatedCube

/-- The fourth roots in exponent order. -/
def phaseOf : Four → ℂ := ![1, Complex.I, -1, -Complex.I]

theorem phaseOf_add (i j : Four) : phaseOf (i+j) = phaseOf i * phaseOf j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseOf, Complex.I_mul_I, Fin.add_def]

theorem phaseOf_injective : Function.Injective phaseOf := by
  intro i j
  fin_cases i <;> fin_cases j
  all_goals
    intro h
    first
    | rfl
    | have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      norm_num [phaseOf, Matrix.cons_val_two, Matrix.cons_val_three] at hr <;>
        norm_num [phaseOf, Matrix.cons_val_two, Matrix.cons_val_three] at hi

/-- The ray table was read directly from the published tetrahedral phase columns. -/
theorem phaseOf_ray (t i : Four) : phaseOf (ray t i) = phaseMatrix tetraH i t := by
  have hs : rootThree * tetraScale = 1 := by
    have h : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num))
    simp only [rootThree, tetraScale, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    exact_mod_cast mul_div_cancel₀ 1 h
  have hsymbol : phaseMatrix tetraH = 1 + tetraNumerator := by
    rw [phaseMatrix, tetraH, smul_smul, hs, one_smul]
  rw [hsymbol]
  fin_cases t <;> fin_cases i <;>
    norm_num [phaseOf, ray, tetraNumerator, Matrix.one_apply, Matrix.cons_val_two,
      Matrix.cons_val_three]

abbrev ComplexCube := Four → Four → Four → ℂ

def ComplexLine (v : Four → ℂ) : Prop :=
  ∃ t : Four, ∀ i, v i = v 0 * phaseMatrix tetraH i t

def ComplexCubeGood (c : ComplexCube) : Prop :=
  (∀ j k, ComplexLine (fun i => c i j k)) ∧
  (∀ i k, ComplexLine (fun j => c i j k)) ∧ ∀ i j, ComplexLine (c i j)

private theorem encodedLine {v : Four → ℂ} {e : Four → Four} {s : ℂ}
    (hs : s ≠ 0) (hv : ComplexLine v) (he : ∀ i, v i = s * phaseOf (e i)) :
    Line e := by
  obtain ⟨t, ht⟩ := hv
  refine ⟨t, fun i => phaseOf_injective ?_⟩
  apply mul_left_cancel₀ hs
  rw [phaseOf_add, phaseOf_ray, ← mul_assoc, ← he i, ← he 0, ht i]

/-- The exponent reduction applies to every complex saturated cube.
The only normalization is the one common nonzero phase at the origin. -/
theorem complex_cube_normalization (z : ComplexCube) (hz : z 0 0 0 ≠ 0)
    (h : ComplexCubeGood z) :
    ∃ c : Cube, c 0 0 0 = 0 ∧ CubeGood c ∧
      ∀ i j k, z i j k = z 0 0 0 * phaseOf (c i j k) := by
  choose α hα using h.1
  choose β hβ using h.2.1 0
  obtain ⟨γ, hγ⟩ := h.2.2 0 0
  let c : Cube := fun i j k => ray γ k + ray (β k) j + ray (α j k) i
  have he (i j k : Four) : z i j k = z 0 0 0 * phaseOf (c i j k) := by
    change ∀ j k i, z i j k = z 0 j k * phaseMatrix tetraH i (α j k) at hα
    change ∀ k j, z 0 j k = z 0 0 k * phaseMatrix tetraH j (β k) at hβ
    rw [hα j k i, hβ k j, hγ k]
    simp [c, phaseOf_add, phaseOf_ray, mul_assoc]
  refine ⟨c, ?_, ⟨?_, ?_, ?_⟩, he⟩
  · simp [c, ray_zero]
  · exact fun j k => encodedLine hz (h.1 j k) (fun i => he i j k)
  · exact fun i k => encodedLine hz (h.2.1 i k) (fun j => he i j k)
  · exact fun i j => encodedLine hz (h.2.2 i j) (he i j)

/-- Bridge from the phase-ray hypothesis on physical tables to the exact
supporting functional on the normalized representative. -/
theorem complex_cube_moment_certificate (z : ComplexCube) (hz : z 0 0 0 ≠ 0)
    (h : ComplexCubeGood z) :
    ∃ c : Cube, (∀ i j k, z i j k = z 0 0 0 * phaseOf (c i j k)) ∧
      SaturatedMomentInequality c := by
  obtain ⟨c, h0, hc, he⟩ := complex_cube_normalization z hz h
  exact ⟨c, he, saturated_moment_inequality c hc h0⟩

end FixedMarginal.SaturatedCube

namespace FixedMarginal.SaturatedCube

private def cgi (z : GI) : ℂ := ⟨z.1, z.2⟩

@[simp] private theorem cgi_add (x y : GI) : cgi (gadd x y) = cgi x + cgi y := by
  apply Complex.ext <;> simp [cgi, gadd]

@[simp] private theorem cgi_mul (x y : GI) : cgi (gmul x y) = cgi x * cgi y := by
  apply Complex.ext <;> simp [cgi, gmul, Complex.mul_re, Complex.mul_im]

@[simp] private theorem cgi_conj (x : GI) : cgi (gconj x) = star (cgi x) := by
  apply Complex.ext <;> simp [cgi, gconj]

@[simp] private theorem cgi_sum {n : ℕ} (f : Fin n → GI) : cgi (gsum f) = ∑ i, cgi (f i) := by
  induction n with
  | zero => apply Complex.ext <;> simp [gsum, cgi, gzero]
  | succ n ih => rw [Fin.sum_univ_succ]; simp [gsum, ih]

@[simp] private theorem cgi_a (i j : Four) : cgi (ga i j) = tetraNumerator i j := by
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [cgi, ga, gzero, tetraNumerator,
      Matrix.cons_val_two, Matrix.cons_val_three]

@[simp] private theorem cgi_phase (i : Four) : cgi (gphase i) = phaseOf i := by
  fin_cases i <;> apply Complex.ext <;> norm_num [cgi, gphase, phaseOf]

/-- Apply the exact tetrahedral numerator to the chosen tensor coordinate. -/
noncomputable def axis₁ (z : ComplexCube) : ComplexCube := fun i j k => ∑ x, tetraNumerator i x * z x j k
noncomputable def axis₂ (z : ComplexCube) : ComplexCube := fun i j k => ∑ x, tetraNumerator j x * z i x k
noncomputable def axis₃ (z : ComplexCube) : ComplexCube := fun i j k => ∑ x, tetraNumerator k x * z i j x

/-- Real part of the unnormalized quadratic pairing. -/
noncomputable def momentPair (z w : ComplexCube) : ℝ :=
  (∑ i, ∑ j, ∑ k, star (z i j k) * w i j k).re

private theorem translateInner (z w : GTable) :
    (ginner z w : ℝ) =
      momentPair (fun i j k => cgi (z i j k)) (fun i j k => cgi (w i j k)) := by
  change (cgi (gsum fun i => gsum fun j => gsum fun k =>
    gmul (gconj (z i j k)) (w i j k))).re = _
  simp only [momentPair, cgi_sum, cgi_mul, cgi_conj]

/-- Interpret all four integer entries as the corresponding complex
expectations with the published tensor numerator. -/
theorem moment_interpretation (c : Cube) :
    let z : ComplexCube := fun i j k => phaseOf (c i j k)
    ((pairMoments c).1 : ℝ) = momentPair z (axis₁ (axis₂ z)) ∧
    ((pairMoments c).2.1 : ℝ) = momentPair z (axis₁ (axis₃ z)) ∧
    ((pairMoments c).2.2 : ℝ) = momentPair z (axis₂ (axis₃ z)) ∧
    (tripleMoment c : ℝ) = momentPair z (axis₁ (axis₂ (axis₃ z))) := by
  dsimp only [pairMoments, tripleMoment]
  constructor
  · rw [translateInner]
    simp [gaxis₁, gaxis₂]
    rfl
  constructor
  · rw [translateInner]
    simp [gaxis₁, gaxis₃]
    rfl
  constructor
  · rw [translateInner]
    simp [gaxis₂, gaxis₃]
    rfl
  · rw [translateInner]
    simp [gaxis₁, gaxis₂, gaxis₃]
    rfl

end FixedMarginal.SaturatedCube

namespace FixedMarginal.SaturatedCube

private theorem interpreted_inequality (c : Cube) (h : SaturatedMomentInequality c) :
    let z : ComplexCube := fun i j k => phaseOf (c i j k)
    0 ≤ 3 * momentPair z (axis₁ (axis₂ (axis₃ z))) -
      2 * (momentPair z (axis₁ (axis₂ z)) + momentPair z (axis₁ (axis₃ z)) +
        momentPair z (axis₂ (axis₃ z))) + 216 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := moment_interpretation c
  dsimp only
  rw [← h₁, ← h₂, ← h₃, ← h₄]
  exact_mod_cast h

private def scaleCube (s : ℂ) (z : ComplexCube) : ComplexCube := fun i j k => s * z i j k

private theorem axes_scale (s : ℂ) (z : ComplexCube) :
    axis₁ (scaleCube s z) = scaleCube s (axis₁ z) ∧
    axis₂ (scaleCube s z) = scaleCube s (axis₂ z) ∧
    axis₃ (scaleCube s z) = scaleCube s (axis₃ z) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    funext i j k
    simp only [axis₁, axis₂, axis₃, scaleCube, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring

private theorem momentPair_scale (s : ℂ) (hs : ‖s‖ = 1) (z w : ComplexCube) :
    momentPair (scaleCube s z) (scaleCube s w) = momentPair z w := by
  have h : (Complex.normSq s : ℂ) = 1 := by
    simp [Complex.normSq_eq_norm_sq, hs]
  rw [Complex.normSq_eq_conj_mul_self] at h
  change star s * s = 1 at h
  unfold momentPair
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [scaleCube, star_mul']
  calc
    _ = (star s * s) * (star (z i j k) * w i j k) := by ring
    _ = _ := by rw [h, one_mul]

/-- The supporting inequality on the actual complex phase table. Each
axis action is multiplication by the published numerator on that factor. -/
theorem saturated_complex_moment_inequality (z : ComplexCube)
    (hz : ‖z 0 0 0‖ = 1) (h : ComplexCubeGood z) :
    0 ≤ 3 * momentPair z (axis₁ (axis₂ (axis₃ z))) -
      2 * (momentPair z (axis₁ (axis₂ z)) + momentPair z (axis₁ (axis₃ z)) +
        momentPair z (axis₂ (axis₃ z))) + 216 := by
  have hn : z 0 0 0 ≠ 0 := by
    intro hn
    simp [hn] at hz
  obtain ⟨c, he, hc⟩ := complex_cube_moment_certificate z hn h
  let w : ComplexCube := fun i j k => phaseOf (c i j k)
  have heq : z = scaleCube (z 0 0 0) w := funext fun i => funext fun j => funext (he i j)
  -- Keep the coefficient fixed when rewriting the table.
  let s := z 0 0 0
  change z = scaleCube s w at heq
  have hs : ‖s‖ = 1 := hz
  rw [heq]
  simp only [(axes_scale s _).1, (axes_scale s _).2.1, (axes_scale s _).2.2,
    momentPair_scale s hs]
  exact interpreted_inequality c hc

end FixedMarginal.SaturatedCube
