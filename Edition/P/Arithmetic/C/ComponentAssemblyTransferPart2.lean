/- Reading edition
Combines previously established independence splitting, extension and prime parameter
bounds to prove the main transfer statement for the given variant.
-/

import P.Arithmetic.P.PrimeCombinationLiftsFromDegreeEstimatesPart2
import P.Arithmetic.P.PrimeParameterBoundsFromScaleGrowthPart2
import P.Arithmetic.P.PreliminaryScaleInequalitiesPart3
import P.Arithmetic.I.IndependentExtensionExistencePart2
import P.Arithmetic.S.StabilizerProjectionDistanceBoundPart2
import P.Arithmetic.A.ApproximateShiftTransferOnGridsPart2
import P.Arithmetic.P.PrependDigitLevelComparisonPart2
import P.Arithmetic.S.ShiftedParameterLevelComparisonPart3
import P.Arithmetic.E.EquivariantProjectedCutExistencePart2
import P.Arithmetic.P.ProjectedThreePointCutComparisonPart2
import P.Arithmetic.V.VarianceDistanceBetweenOrderedLevelsPart2
import P.Arithmetic.F.FirstDigitLineDecompositionPart3
import P.Arithmetic.P.PreTransformOrderBoundsPart2
import P.Arithmetic.T.ThreePointSplitUnderDigitExtensionPart2
import P.Arithmetic.S.ScaledMeetAndPreTransformCommutationPart2
import P.Arithmetic.D.DiagonalDigitPartitionIdentityPart3
import P.Arithmetic.I.IteratedDigitLevelComparisonPart2
import P.Arithmetic.E.EquivariantShiftLevelExistencePart2
import P.Arithmetic.N.NearbyPartitionsDistanceBoundPart2
import P.Arithmetic.P.PairedPartitionDepthStepPart2
import P.Arithmetic.L.LevelDepthSuccessorStatementPart2
import P.Arithmetic.P.ProjectedUpperComparisonPart2
import P.Arithmetic.S.ShiftBoundsFromLevelApproximationPart3
import P.Arithmetic.I.InitialChainTransferForTranslatedCopiesPart2
import P.Arithmetic.I.IndependentSumSplittingPart2
import P.Arithmetic.C.CombinationTranslationLinearityPart2
import P.Arithmetic.C.CombinationDistanceIdentityPart2
import P.Arithmetic.C.CoordinateTransferViaComplementaryIndependencePart2
import P.Arithmetic.S.ShearedChainTranslationEstimatePart2
import P.Arithmetic.B.BoxAverageEstimateAssemblyPart2
import P.Arithmetic.C.ChainShiftAndLowerComparisonPart2
import P.Arithmetic.S.SampledFiberAverageViaNodeEncodingPart2
import P.Arithmetic.E.EnergyStepFromShearedFiberSamplesPart2
import P.Arithmetic.A.ApproximateFixedPointIterationPart3
import P.Arithmetic.R.RationalApproximationFromShiftModelsPart2
import P.Arithmetic.T.ThreePointCutEnergyApproximationPart2
import P.Arithmetic.I.InitialColumnFromChainEstimatesPart2
import P.Arithmetic.S.SuccessorColumnFromProjectedCutsPart3
import P.Arithmetic.D.DiagonalApproximationFromVarianceBoundsPart2

namespace ArithmeticCore.ExtendedVars.canTransfer

open ArithmeticCore.E.PreliminaryApproximation

theorem transfer_of_components : primeCombinationLiftStatement := by
  have hBase : IndependentSumSplit := split_independent_sum
  have hExtend : IndependentExtension := extend_independence
  have hPrimeBounds : PrimeParameterBounds := prime_parameter_bounds
  have hScaleBounds : ScaleBounds := scale_bounds
  have hPreBounds : PreTransformBounds := pre_bounds_of_addition pre_addition
  have hBoxAvg : BoxAverageEstimate := box_average_estimate (coordinate_average hBase extract_constant_term line_average_distance) shifted_box_estimate
  have hBoxConsequence : EnergyStep := energy_step choose_samples hPrimeBounds hScaleBounds hBoxAvg
  have hScaleAux : ApproximateFixedPoint := find_approximate_fixed_point hPrimeBounds hScaleBounds initialize_box hBoxConsequence
  have hExtensionAux : RationalApproximation := rational_approximation hPrimeBounds hScaleBounds hExtend (evaluate_independent_input hExtend)
  have hApproxAux : InitialColumn := initial_column hPrimeBounds hScaleBounds hScaleAux (initial_box_comparison hBase) choose_model hExtensionAux
    compare_model_to_reference compare_approximation_to_model diagonal_identity
  have hPreTransformAux : IteratedPreEstimate := iterate_pre single_pre_step hPreBounds (preserve_relation_under_pre pre_addition hPreBounds) commute_pre_and_scaling
  have hPrimeApproxAux : SuccessorColumn := successor_column hPrimeBounds hScaleBounds (combine_adjacent_models hPrimeBounds hScaleBounds hExtend preserve_distance_under_projection) hExtensionAux
    choose_fourth_term control_fourth_term choose_intermediate_model hPreTransformAux transfer_model_error (scaled_model_estimates hExtend) choose_model compare_approximation_to_model compare_scaled_model
  have instAux : DiagonalApproximation := approximation_on_diagonal hPrimeBounds hScaleBounds compare_scales
  exact @prime_combination_lifts_explicit hPrimeBounds hApproxAux hPrimeApproxAux instAux

end ArithmeticCore.ExtendedVars.canTransfer
