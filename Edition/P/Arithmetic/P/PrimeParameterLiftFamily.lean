/- Reading edition
Build the first column from a fixed point approximation, then pass to successor columns.
The diagonal estimate and level induction turn these approximations into a family of lifts.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationFramework
import P.Arithmetic.I.IntervalCombinationAndTowerConstruction
import P.Arithmetic.M.MonotoneLiftBoundsAndCombinations
import P.Arithmetic.P.PrimeParameterEstimates
import P.Arithmetic.P.PreliminaryScaleInequalities
import P.Arithmetic.I.IndependentExtensionExistence
import P.Arithmetic.P.ProjectionDistanceBoundTransfer
import P.Arithmetic.A.ApproximateShiftInvarianceTransfer
import P.Arithmetic.P.PrependDigitLevelComparison
import P.Arithmetic.S.ShiftedParameterLevelComparison
import P.Arithmetic.E.EquivariantProjectedCutExistence
import P.Arithmetic.P.ProjectedThreePointCutComparison
import P.Arithmetic.V.VarianceControlOfLevelDistance
import P.Arithmetic.F.FirstDigitLineDecomposition
import P.Arithmetic.D.DigitPrependingPreservesOrder
import P.Arithmetic.L.LiftingComparisonsByDigitPrepending
import P.Arithmetic.P.ProjectionCommutesWithDigitPrepending
import P.Arithmetic.D.DiagonalDigitPartitionIdentity
import P.Arithmetic.I.IteratedDigitLevelComparison
import P.Arithmetic.E.EquivariantShiftLevelExistence
import P.Arithmetic.N.NearbyPartitionsDistanceBound
import P.Arithmetic.P.PairedPartitionDepthStep
import P.Arithmetic.L.LevelDepthSuccessorStatement
import P.Arithmetic.P.ProjectedUpperComparison
import P.Arithmetic.S.ShiftBoundsFromLevelApproximation
import P.Arithmetic.I.InitialChainTransferBound
import P.Arithmetic.I.IndependentSumSplitting
import P.Arithmetic.C.CombinationTranslationLinearity
import P.Arithmetic.C.CombinationDistanceIdentity
import P.Arithmetic.I.IndependentCoordinateTransferSplitting
import P.Arithmetic.S.ShearedChainTransferEstimate
import P.Arithmetic.B.BoxAverageEstimateAssembly
import P.Arithmetic.C.ChainCoordinateShiftAndLowerBounds
import P.Arithmetic.S.SampledGenericFiberAverage
import P.Arithmetic.B.BoxEnergyStepByFiberAveraging
import P.Arithmetic.A.ApproximateFixedPointIteration
import P.Arithmetic.R.RationalApproximationByLevelReduction
import P.Arithmetic.B.BoxCutApproximationAtSix
import P.Arithmetic.I.InitialColumnConstruction
import P.Arithmetic.S.SuccessorColumnConstruction
import P.Arithmetic.D.DiagonalApproximationFromVariance
import P.Arithmetic.H.HalfScaleDistanceEstimate
import P.Arithmetic.L.LineTestFamilyConstruction
import P.Arithmetic.W.WeightedNormDefectEstimate
import P.Arithmetic.T.TwoNodeTruncationEstimate
import P.Arithmetic.L.LineFamilyNormAndInterpolation
import P.Arithmetic.S.SuccessiveLevelSymmetry
import P.Arithmetic.T.TwoNodeLineIdentities
import P.Arithmetic.H.HarmonicLevelDistanceEstimates
import P.Arithmetic.N.NumericalSlackForLineDefects
import P.Arithmetic.G.GoodPrimeLineParameterBounds
import P.Arithmetic.I.IntegerStepLiftsOfLevelWitnesses
import P.Arithmetic.R.ReductionOfLiftedCombinations
import P.Arithmetic.W.WeightedCombinationRationalModel
import P.Arithmetic.L.LineFiberFromWeightedAverage
import P.Arithmetic.R.RadiusDoublingFromLineFibers
import P.Arithmetic.I.InitialRadiusFromPreliminaryInduction
import P.Arithmetic.L.LevelApproximationByRadiusGrowth
import P.Arithmetic.D.DensityApproximationFromLevelBounds

namespace ArithmeticCore.E.PrimeLifting

open ArithmeticCore.E.PreliminaryApproximation

theorem provide_lifts : LiftFamily := by
  have hIndependentSumSplit : IndependentSumSplit := split_independent_sum
  have hExtendIndependence : IndependentExtension := extend_independence
  have hPrimeParameters : PrimeParameterBounds := prime_parameter_bounds
  have hScaleBounds : ScaleBounds := scale_bounds
  have hPreBounds : PreTransformBounds := pre_bounds_of_line_decomposition prepend_line_decomposition
  have hBoxAverage : BoxAverageEstimate := box_average_estimate (coordinate_average hIndependentSumSplit extract_constant_term
      interpolation_line_split) shifted_box_estimate
  have hEnergyStep : EnergyStep := energy_step choose_samples hPrimeParameters hScaleBounds hBoxAverage
  have hApproximateFixedPoint : ApproximateFixedPoint :=
      find_approximate_fixed_point hPrimeParameters hScaleBounds initialize_box hEnergyStep
  have hRationalApproximation : RationalApproximation := rational_approximation hPrimeParameters hScaleBounds hExtendIndependence
      (shiftLevelApproximation_of_independentExtension hExtendIndependence)
  have hInitialColumn : InitialColumn := initial_column hPrimeParameters hScaleBounds hApproximateFixedPoint
      (chain_shift_and_lower_bounds hIndependentSumSplit) shift_level_existence hRationalApproximation
    shift_level_partition_bound compare_approximation_to_model diagonal_identity
  have hIteratedPreEstimate : IteratedPreEstimate :=
    iterate_pre single_pre_step hPreBounds (preserve_relation_under_pre prepend_line_decomposition hPreBounds) commute_pre_and_scaling
  have hSuccessorColumn : SuccessorColumn := successor_column hPrimeParameters hScaleBounds
      (combine_adjacent_models hPrimeParameters hScaleBounds hExtendIndependence preserve_distance_under_projection) hRationalApproximation
    projected_cut_existence projected_cut_comparison choose_intermediate_model hIteratedPreEstimate transfer_approx_shift_invariance
        (scaled_model_estimates hExtendIndependence) shift_level_existence compare_approximation_to_model compare_scaled_model
  have hDiagonalApproximation : DiagonalApproximation := approximation_on_diagonal hPrimeParameters hScaleBounds compare_scales
  exact @assemble_lifts hPrimeParameters hInitialColumn hSuccessorColumn hDiagonalApproximation half_scale_distance
      choose_test_family tail_distance line_family_estimates_of_harmonic_balance adjacent_level_order line_norm_bounds
      parameters_at_each_prime
    approximate_weighted_points reduction_distance control_sum_defect two_point_identities normalized_average_distance
        approximate_weighted_sum approximate_fibre extend_to_larger_size small_size_lifts
    induct_on_size conclude_lift_family

end ArithmeticCore.E.PrimeLifting
