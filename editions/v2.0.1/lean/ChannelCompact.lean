import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Compactness and attainment for the three-use phase-mixture distance. -/

open Set
open scoped BigOperators

namespace ChannelCompact

abbrev Sector := Fin 3 → Fin 2
abbrev Index := Fin 4 × Fin 4 × Fin 4
abbrev Table := Sector → ℝ

private def combinations (S : Set Table) (n : ℕ) : Set Table :=
  (fun p : (Fin n → ℝ) × (Fin n → Table) => ∑ i, p.1 i • p.2 i) ''
    ((stdSimplex ℝ (Fin n)).prod (Set.univ.pi fun _ => S))

private theorem combinations_compact {S : Set Table} (hS : IsCompact S) (n : ℕ) :
    IsCompact (combinations S n) := by
  apply ((isCompact_stdSimplex (Fin n)).prod (isCompact_univ_pi fun _ => hS)).image
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

theorem compact_convexHull {S : Set Table} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  let b := Module.finrank ℝ Table + 2
  have heq : convexHull ℝ S = ⋃ n : Fin b, combinations S n.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hz, ha, hw, hsum, hxsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard := ha.card_le_finrank_succ
      have hrank : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ Table :=
        Submodule.finrank_le _
      let n : Fin b := ⟨Fintype.card ι, lt_of_le_of_lt (hcard.trans (Nat.succ_le_succ hrank)) (Nat.lt_succ_self _)⟩
      let e : ι ≃ Fin n.val := Fintype.equivFin ι
      refine Set.mem_iUnion.mpr ⟨n, ⟨(w ∘ e.symm, z ∘ e.symm), ⟨?_, ?_⟩, ?_⟩⟩
      · refine ⟨fun i => (hw (e.symm i)).le, ?_⟩
        exact (Fintype.sum_equiv e w (w ∘ e.symm) (by simp)).symm.trans hsum
      · exact Set.mem_univ_pi.mpr fun i => hz ⟨e.symm i, rfl⟩
      · exact (Fintype.sum_equiv e (fun i => w i • z i)
          (fun i => (w ∘ e.symm) i • (z ∘ e.symm) i) (by simp)).symm.trans hxsum
    · intro hx
      obtain ⟨n, p, ⟨hp, hz⟩, hpx⟩ := Set.mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype p.1 p.2 hp.1 hp.2 (Set.mem_univ_pi.mp hz) hpx
  rw [heq]
  exact isCompact_iUnion fun n => combinations_compact hS n.val

theorem attained_strict_infimum {S : Set Table} (hS : IsCompact S) (hne : S.Nonempty)
    (distance : Table → ℝ) (hc : Continuous distance) (cut : ℝ)
    (hstrict : ∀ v ∈ convexHull ℝ S, cut < distance v) :
    ∃ v ∈ convexHull ℝ S,
      sInf (distance '' convexHull ℝ S) = distance v ∧ cut < distance v := by
  have hK := compact_convexHull hS
  obtain ⟨v, hv, hmin⟩ :=
    hK.exists_isMinOn (hne.mono (subset_convexHull ℝ S)) hc.continuousOn
  have hleast : IsLeast (distance '' convexHull ℝ S) (distance v) := by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmin hy
  exact ⟨v, hv, hleast.csInf_eq, hstrict v hv⟩

/-- The flat phase cube, with each complex component on the unit circle. -/
def phaseCube : Set (Index → ℂ) :=
  Set.univ.pi fun _ => Metric.sphere (0 : ℂ) 1

theorem phaseCube_compact : IsCompact phaseCube :=
  isCompact_univ_pi fun _ => isCompact_sphere _ _

theorem phaseCube_nonempty : phaseCube.Nonempty := by
  refine ⟨fun _ => (1 : ℂ), Set.mem_univ_pi.mpr fun _ => ?_⟩
  simp

/-- Normalized projector expectation `Re(z† Pₛ z) / 64`. -/
noncomputable def sectorImage (P : Sector → Index → Index → ℂ) (z : Index → ℂ) :
    Table := fun s =>
  ((∑ i, ∑ j, starRingEnd ℂ (z i) * P s i j * z j).re) / 64

theorem sectorImage_continuous (P : Sector → Index → Index → ℂ) :
    Continuous (sectorImage P) := by
  apply continuous_pi
  intro s
  exact (Complex.continuous_re.comp
    (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (((Complex.continuous_conj.comp (continuous_apply i)).mul continuous_const).mul
        (continuous_apply j)))).div_const _

/-- Finite phase mixtures in the eight measured sector coordinates. -/
def phaseMixtures (P : Sector → Index → Index → ℂ) : Set Table :=
  convexHull ℝ (sectorImage P '' phaseCube)

theorem phaseMixtures_compact (P : Sector → Index → Index → ℂ) :
    IsCompact (phaseMixtures P) :=
  compact_convexHull (phaseCube_compact.image (sectorImage_continuous P))

theorem mem_phaseMixtures {P : Sector → Index → Index → ℂ} {v : Table} :
    v ∈ phaseMixtures P ↔
      ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (z : ι → Index → ℂ),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ phaseCube) ∧
        ∑ i, w i • sectorImage P (z i) = v := by
  classical
  change v ∈ convexHull ℝ (sectorImage P '' phaseCube) ↔ _
  rw [mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨ι, _, w, y, hw, hsum, hy, hv⟩
    choose z hz he using hy
    exact ⟨ι, inferInstance, w, z, hw, hsum, hz, by simpa only [he] using hv⟩
  · rintro ⟨ι, _, w, z, hw, hsum, hz, hv⟩
    exact ⟨ι, inferInstance, w, sectorImage P ∘ z, hw, hsum, fun i => ⟨z i, hz i, rfl⟩, hv⟩

noncomputable def sectorDistance (t v : Table) : ℝ :=
  ∑ s, |t s - v s|

theorem strict_phase_infimum (P : Sector → Index → Index → ℂ) (t : Table) (cut : ℝ)
    (hstrict : ∀ v ∈ phaseMixtures P, cut < sectorDistance t v) :
    ∃ v ∈ phaseMixtures P,
      sInf (sectorDistance t '' phaseMixtures P) = sectorDistance t v ∧
      cut < sInf (sectorDistance t '' phaseMixtures P) := by
  have hc : Continuous (sectorDistance t) :=
    continuous_finset_sum _ fun s _ => (continuous_const.sub (continuous_apply s)).abs
  obtain ⟨v, hv, he, hs⟩ := attained_strict_infimum
    (phaseCube_compact.image (sectorImage_continuous P)) (phaseCube_nonempty.image _)
    (sectorDistance t) hc cut hstrict
  exact ⟨v, hv, he, he.symm ▸ hs⟩

#print axioms strict_phase_infimum
#print axioms mem_phaseMixtures

end ChannelCompact
