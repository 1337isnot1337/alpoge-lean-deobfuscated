/- Reading edition
Packages growth, integrality, uniform box, and error conditions on the scaling parameters
used in constructing profile families.
-/

module
public import P.Zeta.S.ScaleParameterHypotheses

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction
open ZeroEstimates

structure ProfileScaleHypotheses (ce c : ℕ) (B x : ℝ) (sc : InfiniteDepthScaling) (h : ℝ) : Prop where
  hundred_le_T : x ^ c ≤ sc.T
  scaled_linear_term_le_fourth_pow : sc.n ≤ ⌈x⌉₊
  hLowScale : h⁻¹ ≤ sc.τ
  hPowLeH : sc.T ^ c ≤ h
  lamLower : (h * sc.T) ^ c ≤ sc.lo
  lambdaLe : (h * sc.T) ^ c ≤ sc.ω.Λ
  lowerBound4 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.InDyadicRange ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  tauLe : sc.Y ≤ 2 * sc.lo
  hLogBound18 : Real.log sc.Y ≤ B * Real.log x
  scaleCondition : (h * sc.T) ^ c ≤ sc.G
  lambdaLower : sc.G ^ c ≤ sc.ω.Λ
  eEq : sc.e = (sc.T ^ ce)⁻¹
  tauLower : sc.T * h⁻¹ ≤ sc.τ

end ZetaTheory.ProfileFamilyConstruction
