import ChannelCompact
import FixedMarginal.SaturatedChannelBridge

/-! Internal integration check against the existing tetrahedral proof. -/

open scoped BigOperators Matrix
open FixedMarginal FixedMarginal.SaturatedChannelBridge
open ChannelCompact

namespace ChannelCompact

private theorem physical_sector_eq (z : Index → ℂ) (s : Sector) :
    sectorImage sectorProjection z s = phaseSector (fun i j k => z (i,j,k)) s := by
  simp only [sectorImage, phaseSector, cubeExpectation, Matrix.mulVec, dotProduct,
    Finset.mul_sum, starRingEnd_apply, mul_assoc]
  rfl

theorem tetrahedral_strict_phase_infimum (a : ℝ) (ha : tetraSliceQ < a) (ha1 : a ≤ 1) :
    ∃ v ∈ phaseMixtures sectorProjection,
      sInf (sectorDistance (targetSector a) '' phaseMixtures sectorProjection) =
        sectorDistance (targetSector a) v ∧
      2 * (a - tetraSliceQ) <
        sInf (sectorDistance (targetSector a) '' phaseMixtures sectorProjection) := by
  apply strict_phase_infimum
  intro v hv
  obtain ⟨ι, _, w, z, hw, hsum, hz, hvsum⟩ := mem_phaseMixtures.mp hv
  let zz := fun (i : ι) j k l => z i (j,k,l)
  have hz' : ∀ i j k l, ‖zz i j k l‖ = 1 := by
    intro i j k l
    simpa [zz, Metric.mem_sphere, dist_zero_right] using Set.mem_univ_pi.mp (hz i) (j,k,l)
  have he : v = mixedPhaseSector w zz := by
    rw [← hvsum]
    funext s
    simp [mixedPhaseSector, zz, Finset.sum_apply, physical_sector_eq]
  rw [he]
  exact mixedPhaseSector_l1_strict w zz hw hsum hz' a ha ha1

#print axioms tetrahedral_strict_phase_infimum

end ChannelCompact
