/- Reading edition
Proves that linearly independent weighted homogeneous polynomials in theta coordinates
number at most K·(j+l+1)^{g(g+1)/2+g} by reducing to a weighted polynomial counting bound.
-/

import P.Periods.W.WeightedThetaPolynomialDimensionBoundPart2
import P.AdditionalResults.N.NineModuleBundleExtensionPart2

namespace PeriodLatticeRealization

open Transcendence.K Matrix ArithmeticCore.AbelianHeights2 MvPolynomial

open MeasureTheory

theorem weighted_dimension_bound : weightedDimensionBound := by
  refine fun g M => (weighted_theta_polynomial_count_bound g M).imp fun K h j l _ s hs hi => h j l s hs ?_
  rw [Fintype.linearIndependent_iff] at hi ⊢
  refine fun c hc => hi c (funext fun τ => funext fun a => ?_)
  have cont (G) : Continuous (thetaPolyFunction M τ.1 G) := (continuous_eval G).comp (continuous_pi (by
    rintro (b | b)
    exacts [continuous_const, (differentiable_theta_series τ.2 b).continuous]))
  have zero (z) : ∑ G : s, c G * thetaPolyFunction M τ.1 G z = 0 := by simpa [thetaPolyFunction] using congrFun hc (τ, z)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, thetaPolyFourierCoeffs, scaledFourierCoeff, ← integral_const_mul,
    ← mul_assoc]
  rw [← integral_finsetSum _ fun G _ => Continuous.continuousOn (by fun_prop) |>.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)]
  simp only [← Finset.sum_mul, zero, zero_mul, integral_zero, Pi.zero_apply]

end PeriodLatticeRealization
