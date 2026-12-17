/- Reading edition
Bundles the scale, logarithmic, and prime-power admissibility hypotheses on a single
scaling environment, including integrality of the lower scale and a dyadic-range
thinness condition. Nothing is proved here. The namespace name
`WeightedStepFiberCompatibility` describes no weighted step, fiber, or compatibility
relation in this file. The field `log_square_le_of_size` states a plain logarithm
bound with no square, and `lowerBound4` states an integrality equality, not a lower
bound.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates

structure ScaleBounds7 (c : ℕ) (Θ : ℝ) (sc : InfiniteDepthScaling) (h η : ℝ) (M : ℕ) : Prop where
  prime_power_scale_of_bounds : PrimePowerApproximation.isAdmissible2 sc
  power_bound : sc.e ≤ (sc.T ^ c)⁻¹
  hLowScale : h⁻¹ ≤ sc.τ
  lamLower : (h * sc.T) ^ c ≤ sc.lo
  lambdaLe : (h * sc.T) ^ c ≤ sc.ω.Λ
  lowerBound4 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.InDyadicRange ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  tauLe : sc.Y ≤ 2 * sc.lo
  scaleCondition : (h * sc.T) ^ c ≤ sc.G
  powerBound2 : Θ ^ c ≤ sc.T
  threshold_le_half : sc.T ^ c ≤ h
  hMLePow : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  etaPos : 0 < η
  etaLe : η ≤ Θ ^ (-(c : ℝ))
  log_square_le_of_size : Real.log sc.T ≤ Θ
  nLe : Real.log sc.Y ≤ Θ
  secondUpperBound : sc.n * Real.log sc.Y ≤ Θ
  rpowEq : sc.T ^ (-(1 / 2 : ℝ)) ≤ η
  lambdaLower2 : sc.G ^ c ≤ sc.ω.Λ

end ZetaTheory.WeightedStepFiberCompatibility
