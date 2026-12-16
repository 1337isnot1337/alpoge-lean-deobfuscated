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

/-!
# A triangular induction for prime lifts

Project 11 · P.M98521 · lines 65–84. Based on the proof by Alpöge,
Anonymous and Claude. The hypotheses live inside `LiftFamily`. For a
degree theory satisfying the estimates at 2000, positive n, and scales
t and J satisfying its three inequalities, the conclusion is a family
of prime combination lifts with frame approximations.

The part to picture is the triangle of pairs (k, j) with k ≤ j ≤ n.
Fix a paired system T with the degree and scale estimates in
`InitialColumn`. Write I(k, j) for `levelApproxInvariant d T k j`.

* First prove I(0, j) for every j ≤ n.
* For k ≤ j < n, use I(k, j + 1) and I(k, j) to prove I(k + 1, j + 1).
* On reaching I(j, j), extract a rational approximation at level j.

For n ≥ 2, I(1, 1) needs both I(0, 1) and I(0, 0). At the next
level, I(2, 2) needs I(1, 2) and I(1, 1). The successor rule uses two
neighbours, which is why initializing the full column matters.

The triangle supplies the initial radius in `small_size_lifts`.
The weighted sum estimates yield a radius doubling step via
`approximate_fibre` and `extend_to_larger_size`. The lemma `induct_on_size`
combines those two inputs. Its result is passed to `conclude_lift_family`.
The call to `assemble_lifts` below puts these steps together.
-/

namespace ArithmeticCore.E.PrimeLifting

open ArithmeticCore.E.PreliminaryApproximation

/-- Combine the triangular induction with radius doubling to obtain `LiftFamily`. -/
theorem prime_combination_lifts : LiftFamily := by
  have splitSum : IndependentSumSplit := split_independent_sum
  have extendIndep : IndependentExtension := extend_independence
  have primeBounds : PrimeParameterBounds := prime_parameter_bounds
  have scales : ScaleBounds := scale_bounds

  -- The coordinate estimate gives an average over a box. Sampling converts it
  -- to an energy step, which is the input to the approximate fixed point lemma.
  have boxAverage : BoxAverageEstimate :=
    box_average_estimate (coordinate_average splitSum extract_constant_term interpolation_line_split)
      shifted_box_estimate
  have energyStep : EnergyStep := energy_step choose_samples primeBounds scales boxAverage
  have fixedPoint : ApproximateFixedPoint :=
    find_approximate_fixed_point primeBounds scales initialize_box energyStep
  have approximate : RationalApproximation :=
    rational_approximation primeBounds scales extendIndep (shiftLevelApproximation_of_independentExtension extendIndep)

  -- Initialize I(0, j) using the fixed point and the independent input.
  have initial : InitialColumn :=
    initial_column primeBounds scales fixedPoint (chain_shift_and_lower_bounds splitSum) shift_level_existence
      approximate shift_level_partition_bound compare_approximation_to_model diagonal_identity

  -- Compare two adjacent levels to advance from column k to column k + 1.
  have preBounds : PreTransformBounds := pre_bounds_of_line_decomposition prepend_line_decomposition
  have iterated : IteratedPreEstimate :=
    iterate_pre single_pre_step preBounds (preserve_relation_under_pre prepend_line_decomposition preBounds)
      commute_pre_and_scaling
  have advance : SuccessorColumn :=
    successor_column primeBounds scales
      (combine_adjacent_models primeBounds scales extendIndep preserve_distance_under_projection)
      approximate projected_cut_existence projected_cut_comparison choose_intermediate_model iterated
      transfer_approx_shift_invariance (scaled_model_estimates extendIndep) shift_level_existence
      compare_approximation_to_model compare_scaled_model
  have diagonal : DiagonalApproximation :=
    approximation_on_diagonal primeBounds scales compare_scales

  -- Read off the diagonal, bound the errors in weighted sums, then induct on size.
  exact @assemble_lifts primeBounds initial advance diagonal
    half_scale_distance choose_test_family tail_distance line_family_estimates_of_harmonic_balance
    adjacent_level_order line_norm_bounds parameters_at_each_prime approximate_weighted_points
    reduction_distance control_sum_defect two_point_identities normalized_average_distance
    approximate_weighted_sum approximate_fibre extend_to_larger_size small_size_lifts
    induct_on_size conclude_lift_family

end ArithmeticCore.E.PrimeLifting
