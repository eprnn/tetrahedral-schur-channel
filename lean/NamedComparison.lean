import ChannelFinalBridge
import FixedMarginal.CollectiveDistance

/-! Comparison under one common physical dephasing parameter. -/

open scoped Matrix Kronecker
open FixedMarginal ChannelFinalBridge

namespace NamedComparison

/-- The three-use target uses the same one-use symbol as collectiveTarget. -/
theorem three_use_target_at_noise (noise : ℝ) :
    targetSymbol (1 - noise / 2) =
      radialSymbol (1 - noise) ⊗ₖ (radialSymbol (1 - noise) ⊗ₖ radialSymbol (1 - noise)) := by
  unfold targetSymbol
  rw [show 2 * (1 - noise / 2) - 1 = 1 - noise by ring]

/-- The actual two-use variational optimum strictly precedes the infimum of
the unrestricted three-use diamond distances at the same subthreshold noise. -/
theorem two_use_infimum_lt_three_use_infimum (noise : ℝ)
    (hn : 0 ≤ noise) (h : noise < noiseThreshold) :
    sInf (achievableCollectiveErrors noise) = noiseThreshold - noise ∧
      sInf (achievableCollectiveErrors noise) < unrestrictedDiamondInf (1 - noise / 2) := by
  have hn1 : noise ≤ 1 := by
    unfold noiseThreshold at h
    linarith [Real.sqrt_nonneg 3]
  have hTwo := (collective_distance_isLeast noise hn hn1).csInf_eq
  have hGap : collectiveGap noise = noiseThreshold - noise := by
    change max 0 (noiseThreshold - noise) = _
    exact max_eq_right (sub_nonneg.mpr h.le)
  rw [hGap] at hTwo
  exact ⟨hTwo, hTwo.symm ▸ below_noiseThreshold noise hn h⟩

#print axioms three_use_target_at_noise
#print axioms two_use_infimum_lt_three_use_infimum

end NamedComparison
