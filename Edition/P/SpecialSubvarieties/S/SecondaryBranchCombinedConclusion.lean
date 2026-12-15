/- Reading edition
Combines a long list of imported analytic, arithmetic and Galois-theoretic inputs to
establish the concluding statement of the secondary proof branch.
-/

import P.SpecialSubvarieties.R.RecordCountingImplicationSchemes
import P.SpecialSubvarieties.A.AugmentedSiegelCoordinateCharts
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds

set_option autoImplicit false
namespace ShimuraComponentBounds.Proof3
open ZilberPink3.C GrowthBounds GrowthBounds.P

theorem uniform_coordinate_definability (profileMoment : ThetaAnalyticFoundations) (thetaDecomposition_holds : ThetaDecomposition2) (auxInput5 : NormalizedThetaEstimates) (adj : AlgebraicExtensionZeroBound) (degreeHyp : ComplexDegreeClosureRules) (reduced_siegel_parametrization : ReducedSiegelParametrization) (ch : BoundedFrobeniusPrime) (exists_int_lift_of_reduction : BoundedResidueBasisDegree) (nz : arithmeticSubgroup) (coe : PeriodDomainCompatibility)
    (thetaDifferentialClosure_proof : ThetaDifferentialClosure) (auxiliary_bound_of_function_estimate : LocalIntegrality2) (lim : TaggedLimitProperty) : ShimuraComponentBounds.C.PfaffianTupleParametrization := fun g r a M b R hWeightedBound hb hr => by
  have hRLower : 65536 ≤ R := hWeightedBound.hundred_le_lam.mono hb
  obtain ⟨I, hOneLeI, hAlphaAddThreeLePow, L, Y, z, s, h1, h2, h3, h4, h5, hDepthExpLower, h7⟩ := exists_bounded_augmented_chart profileMoment thetaDecomposition_holds auxInput5 adj degreeHyp reduced_siegel_parametrization ch exists_int_lift_of_reduction nz coe thetaDifferentialClosure_proof auxiliary_bound_of_function_estimate lim hWeightedBound hb hr
    (B := PureShimuraBounds2.A 9 R) ((ShimuraComponentBounds.explicit_le_ack_six (by omega) (by omega)).trans (ShimuraComponentBounds.ackIterate_mono (m := 1) (by norm_num) R))
  exact ⟨I, hOneLeI, hAlphaAddThreeLePow, L, Y, z, s, h1, PureShimuraBounds2.HeightSizeComparisons.NormalizedModelCoordinates.tower_zero_bound_mono h2 (by norm_num), h3, h4, h5,
    fun p hp => hDepthExpLower p ⟨hp.1, p, hp, fun i j => by simp⟩, h7⟩

end ShimuraComponentBounds.Proof3
