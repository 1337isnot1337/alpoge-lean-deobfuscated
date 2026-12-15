/- Reading edition
Combines individual construction and comparison results into full and reduced collections
of fiber laws, then derives the transfer statement from either collection.
-/

import P.Arithmetic.T.TransvectionFiberLawDependencies

namespace ArithmeticCore.E.WindowWeightTheory
open ArithmeticCore.E.DegreeCompatible

theorem assemble_full_transvection_fiber_laws (hV : wittCoordinateLaws) (hW : limitEstimateLaws) (hR : DegreeTransferLaws)
    (initial_of_hypotheses : DatumOfVariationFromLaws)
    (secondary_of_hypotheses : TransvectionVariationFromLaws)
    (auxiliary_of_hypotheses : GeodesicDatumFromLaws)
    (base_of_hypotheses : FiberAdaptednessFromLaws)
    (supporting_of_hypotheses : InterlacingMassBoundsFromLaws)
    (left_of_base : FiberBoundsOfAdaptedness)
    (right_of_base : NormInvarianceOfAdaptedness)
    (combine_base_consequences : LocalDistanceOfFiberBoundsAndNorm)
    (additional_of_hypotheses : CoordinateCombinationFromLaws)
    (consequence_of_base_left : ReductionEstimateOfFiberBounds)
    (combine_consequences : FiberComparisonOfIntermediateBounds) :
    FullTransvectionFiberLaws := by
  have hInitial12 : DatumOfTotalVariationBounds := initial_of_hypotheses hV hW hR
  have hSecondary2 : TransvectionTotalVariationBound := secondary_of_hypotheses hV hW hR
  have auxiliary_estimate_of_coordinate_laws : DatumOfGeodesicProfile := auxiliary_of_hypotheses hV hW hR
  have discriminant_second_factor_adapted : AdaptedOfWithinBounds := base_of_hypotheses hV hW hR
  have interlacing_mass_difference_bounds : InterlacingMassDifferenceBounds := supporting_of_hypotheses hV hW hR
  have generic_fiber_bounds_of_adaptedness : LeftEstimate := left_of_base hV hW hR discriminant_second_factor_adapted
  have generic_fiber_norm_eq_of_adaptedness : CenteredFiberNormInvariant := right_of_base hV hW hR discriminant_second_factor_adapted
  have interpolation_of_fiber_estimates : FiltrationInterpolation := combine_base_consequences hV hW hR discriminant_second_factor_adapted generic_fiber_bounds_of_adaptedness generic_fiber_norm_eq_of_adaptedness
  have coordinate_combination_bounds : PrimePowerCombinationApproximation := additional_of_hypotheses hV hW hR
  have filtrationFiber : DegreeEstimate := consequence_of_base_left hV hW hR discriminant_second_factor_adapted generic_fiber_bounds_of_adaptedness
  have hCombinedResult : ThreeTermComparison := combine_consequences hV hW hR discriminant_second_factor_adapted generic_fiber_bounds_of_adaptedness generic_fiber_norm_eq_of_adaptedness interlacing_mass_difference_bounds coordinate_combination_bounds filtrationFiber
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem transfer_of_full_transvection_laws (hV : wittCoordinateLaws) (hW : limitEstimateLaws) (hR : DegreeTransferLaws) (hF : FullTransvectionFiberLaws) (hFinal4 : TransferOfFullFiberLaws) : TransvectionTransferStatement :=
  hFinal4 hV hW hR hF

theorem window_estimates_of_implications (hV : wittCoordinateLaws) (hW : limitEstimateLaws) (hR : DegreeTransferLaws)
    (auxiliary_of_hypotheses : GeodesicDatumFromLaws)
    (base_of_hypotheses : FiberAdaptednessFromLaws)
    (supporting_of_hypotheses : InterlacingMassBoundsFromLaws)
    (left_of_base : FiberBoundsOfAdaptedness)
    (right_of_base : NormInvarianceOfAdaptedness)
    (combine_base_consequences : LocalDistanceOfFiberBoundsAndNorm)
    (additional_of_hypotheses : CoordinateCombinationFromLaws)
    (consequence_of_base_left : ReductionEstimateOfFiberBounds)
    (combine_consequences : FiberComparisonOfIntermediateBounds) :
    CoreTransvectionFiberLaws := by
  have auxiliary_estimate_of_coordinate_laws : DatumOfGeodesicProfile := auxiliary_of_hypotheses hV hW hR
  have discriminant_second_factor_adapted : AdaptedOfWithinBounds := base_of_hypotheses hV hW hR
  have interlacing_mass_difference_bounds : InterlacingMassDifferenceBounds := supporting_of_hypotheses hV hW hR
  have generic_fiber_bounds_of_adaptedness : LeftEstimate := left_of_base hV hW hR discriminant_second_factor_adapted
  have generic_fiber_norm_eq_of_adaptedness : CenteredFiberNormInvariant := right_of_base hV hW hR discriminant_second_factor_adapted
  have interpolation_of_fiber_estimates : FiltrationInterpolation := combine_base_consequences hV hW hR discriminant_second_factor_adapted generic_fiber_bounds_of_adaptedness generic_fiber_norm_eq_of_adaptedness
  have coordinate_combination_bounds : PrimePowerCombinationApproximation := additional_of_hypotheses hV hW hR
  have filtrationFiber : DegreeEstimate := consequence_of_base_left hV hW hR discriminant_second_factor_adapted generic_fiber_bounds_of_adaptedness
  have hCombinedResult : ThreeTermComparison := combine_consequences hV hW hR discriminant_second_factor_adapted generic_fiber_bounds_of_adaptedness generic_fiber_norm_eq_of_adaptedness interlacing_mass_difference_bounds coordinate_combination_bounds filtrationFiber
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem window_conclusion_of_estimates (hV : wittCoordinateLaws) (hW : limitEstimateLaws) (hR : DegreeTransferLaws) (hF : CoreTransvectionFiberLaws)
    (hFinal4 : TransferOfCoreFiberLaws) : TransvectionTransferStatement :=
  hFinal4 hV hW hR hF

end ArithmeticCore.E.WindowWeightTheory
