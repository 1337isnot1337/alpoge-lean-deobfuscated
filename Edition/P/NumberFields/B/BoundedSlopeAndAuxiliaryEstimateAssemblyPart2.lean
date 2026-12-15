/- Reading edition
Combines slope bounds, height transfer, lifting constructions, and parameter estimates
into the bounded slope input and auxiliary parameter estimates.
-/

import P.NumberFields.A.AlmostSuperadditivityAssemblyVariant
import P.NumberFields.G.GoodPrimeCountingFilterPart2
import P.NumberFields.L.LogHouseAndLogNormLawsPart2
import P.NumberFields.P.PrimeLogSumsAndGlobalHeightTransferPart2
import P.NumberFields.B.BlockGramDistanceUpperBoundsPart2
import P.NumberFields.F.FiltrationTruncationAndFrameShearsPart2
import P.NumberFields.U.UnimodularCoordinateReductionPart2
import P.NumberFields.P.PartialCoordinateShiftProfileBoundsPart2
import P.NumberFields.S.ScaledUniformIntegerSumProfilesPart2
import P.NumberFields.C.CommonPrimeRepresentationTransferPart2
import P.NumberFields.Z.ZeroRepresentationAndDistanceTransferPart2
import P.NumberFields.B.BoundedIntegerReductionEstimatesPart2
import P.NumberFields.F.FramePreservationUnderPairedRowShearsPart2
import P.NumberFields.S.SurjectiveModularMapsAndCenteredNormsPart2
import P.NumberFields.C.CenteredFiltrationDistanceComparisonPart2
import P.NumberFields.D.DirectSumFrameRepresentationsPart2
import P.NumberFields.C.ConeMetricHalvingEstimatePart2
import P.NumberFields.R.RecursiveScaleCardinalityAndRangePart2
import P.NumberFields.F.FrobeniusModelFromWittHomCountsPart2
import P.NumberFields.L.LiftTransportErrorBoundsPart2
import P.NumberFields.B.BasicLiftConstructionAndMonotonicityPart2
import P.NumberFields.N.NonexceptionalScaleAssemblyPart2
import P.NumberFields.C.CenteredAveragedLiftEstimatePart3
import P.NumberFields.R.ReplicatedBlockLiftDistanceReductionPart2
import P.NumberFields.S.ScaledSumLiftReductionPart2
import P.NumberFields.I.IntegralBasisHouseEstimatesVariant
import P.NumberFields.O.OrderWeightIndicatorIdentitiesPart2
import P.NumberFields.O.OrderRespectingMatrixInductionPart2
import P.NumberFields.L.LocalRepresentationRowOperationsPart2
import P.NumberFields.P.PairedFrameGramAndDistanceBoundsPart2
import P.NumberFields.B.BoundedIntegralBlockShearsPart2
import P.NumberFields.L.LiftCombineStepEstimatesPart3
import P.NumberFields.P.PrimeSelectionAndTransferBoundsPart2
import P.NumberFields.F.FiltrationComparisonFromClosurePart2
import P.NumberFields.C.CutParameterChainStepPart2
import P.NumberFields.O.OrderedLiftEstimateAssemblyPart2
import P.NumberFields.P.PrimeSelectionClosureLawsPart2
import P.NumberFields.P.PrimeSelectionLiftCombinationPart2
import P.NumberFields.A.AdjacentLevelLiftConstructionPart2
import P.NumberFields.L.LiftIterationSingleCoordinatesPart2
import P.NumberFields.O.OrderedLiftSquarefreeMonomialFramesPart3
import P.NumberFields.L.LiftMergeStepVariant
import P.NumberFields.W.WeightedFlagFinalLift
import P.NumberFields.B.BlockDiagonalWeightsAndShiftLift
import P.NumberFields.R.RelabelingAndModularDistance
import P.NumberFields.E.ExchangeBasedEquivariantRenaming
import P.NumberFields.L.LevelLiftingWithNestedIndexSets
import P.NumberFields.I.IteratedLiftingWithRetainedIndices
import P.NumberFields.B.BoundedFiltrationLawsFromTransferPart2
import P.NumberFields.S.SeparatedRowShearTransferPart2
import P.NumberFields.S.ShearFrameLawsCopy
import P.NumberFields.R.ReindexedRepresentationTransferPart2
import P.NumberFields.S.SeparatedDigitPairRepresentationPart2
import P.NumberFields.P.ProfileRenamingErrorBounds
import P.NumberFields.R.RepresentationMetricReductionPart2
import P.NumberFields.L.LocalityAndSingleStepContractionPart2
import P.NumberFields.W.WittRepresentativeHeightAssembly
import P.NumberFields.A.ArithmeticShearConstantEstimatesPart2
import P.NumberFields.I.IntegralRepresentationDistanceCopy
import P.NumberFields.D.DisjointScaleTransferWithSharedColumns
import P.NumberFields.D.DisjointCopiesWithFixedCoordinates
import P.NumberFields.C.CenteredFiltrationConstrainedValueBoundPart2
import P.NumberFields.E.EquivariantActionCompatibilityPart2
import P.NumberFields.T.TopIndexedChainIndexBounds
import P.NumberFields.C.ChainShearsAtIndexZero
import P.NumberFields.L.LayeredWeightNormAndApproximation
import P.NumberFields.Z.ZeroExtensionAndAffineHeightEstimates
import P.NumberFields.B.BoundedProductsFromDisjointProfiles
import P.NumberFields.U.UniformIntegralGroupContractionsPart2
import P.NumberFields.T.TopIndexedPartialTransfer
import P.NumberFields.S.ScaledTowerPointDistanceEstimatesPart2
import P.NumberFields.S.SplitEmptyFinsetEquivAndRenaming
import P.NumberFields.M.MidpointRenamingPairingBoundPart2
import P.NumberFields.T.TowerHeightReductionCorePart2
import P.NumberFields.T.TowerEstimateAssemblyVariant
import P.NumberFields.E.ExpansionWeightedBoundVariant
import P.NumberFields.S.SmallShearDisplacementByRenamingPart2
import P.NumberFields.T.TowerPointComparisonByCenteringPart2
import P.NumberFields.T.TowerPointShearReductionVariant
import P.NumberFields.E.ExponentRenamingReductionVariant
import P.NumberFields.R.ReductionStabilizerConstructionPart2
import P.NumberFields.L.LayeredFrameRepresentationEstimatesPart2
import P.NumberFields.S.StepValueExistenceReductionPart2
import P.NumberFields.B.BoundedFrameEvaluationExistencePart2
import P.NumberFields.S.ShiftedWeightValueSeparationPart2
import P.NumberFields.R.ReductionLatticeDistanceLawsPart2
import P.NumberFields.L.LocalApproximationLatticeLawsPart3
import P.NumberFields.S.ShearedLocalNetworkTransferPart2
import P.NumberFields.R.RenamingInvarianceAndAtomErrorsPart3
import P.NumberFields.C.CenteredIndicatorPerturbationBoundsPart3
import P.NumberFields.R.RectangleThresholdReductionProofPart2
import P.NumberFields.P.PrimeFrameCoefficientAndNormBoundsPart2
import P.NumberFields.S.StageValuesFromLocalApproximationPart2
import P.NumberFields.U.UniformityBoundsShiftedHouse
import P.NumberFields.L.LiouvilleFromFiltrationBoundsPart3
import P.NumberFields.S.SimultaneousGoodPrimeListBoundsPart3
import P.NumberFields.L.LatticeExpressionAtomCountingPart3
import P.NumberFields.I.IntegerHouseBoundsAndValuation
import P.NumberFields.B.BoundedCoreSlopeAssemblyPart3
import P.NumberFields.P.PairedUnitRowScalingForFramesPart2
import P.NumberFields.L.LatticeEvalCongruenceAndFrameAssemblyPart3
import P.NumberFields.A.AuxiliaryBaseSplitBudgetVariant
import P.NumberFields.R.RecursiveScaleTransferBounds
import P.NumberFields.F.FrobeniusParameterBoundsVariant
import P.NumberFields.E.EntropyAndPrimeParameterBoundsPart3
import P.NumberFields.F.FrobeniusCountingErrorEstimatesPart2
import P.NumberFields.P.ParameterAssemblyStepCopy
import P.NumberFields.F.FrobeniusHeightViaTwentiethRootsPart3
import P.NumberFields.F.FrobeniusLiftErrorAssemblyPart3

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

theorem bounded_slope_input : SlopeInputs where
  hSlopeInput := good_primes_filter_holds
  log_house_product_and_norm_bounds := log_house_laws_hold
  transfer := global_height_reduction
  hSlopeAux := block_gram_distance_bounds
  hSlopeBase := model_point_geometry
  hSlopeStep := coordinate_change_holds
  hSlopeControl := coordinate_shift_profile_estimates
  hSlopeEstimate2 := scaled_sum_profile_estimates
  hSlopeTransfer := common_prime_transfer
  hStepTransfer := representation_distance_transfer
  hSlopeIntermediate := bounded_integer_reduction_estimate
  hBaseIntermediate := row_shear_reduction
  hBaseTransfer := modular_input_estimates
  midpoint := busemann_dist_estimate
  hBaseStep := local_approx_sum_holds
  hSlopePrelim := cone_halving_distance_bound
  hSlopeData := preliminary_bounds_holds
  hSlopeCount := heights_combination_holds

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  finish := lift_transfer_of_inputs
  hBaseFinish := basic_lift_properties_of_inputs
  hTransferFinish := scale_assembly_reduction
  hPrelimFinish := centered_lift_estimate
  hStepFinish2 := lift_distance_reduction
  hStepFinish := scaled_sum_lift_reduction
  omega_exists := integral_basis_consequence
  bounded_exponent_order_properties := order_weight_identities
  hOrderAux3 := weight_vector_gram_consequence
  swapAt := local_row_operations_of_inputs
  hBaseOrder := frame_gram_order_step
  bounded_block_shear := bounded_block_shear_of_base
  hIntermediateOrder := lift_combine_step
  hOrderTransfer := transfer_bound_step
  hStageBase := local_proximity_estimate
  hSlopeReduction := long_chain_step
  hSlopeFinish := shear_chain_step
  hOrderFinish2 := prime_selection_closure_laws
  hCombinedOrder := lift_combination_step
  hCombinedFinish := lift_doubling_step_holds
  hIntAll := lift_iteration_step
  hOrderFinish := ordered_lift_step
  hOrderConclusion := lift_merge_step
  baseProperty := weighted_shift_lift_step
  hFinalOrder := lift_final_step
  relabel_preserves_independence := relabel_preserves_independence
  slope_estimate_of_combined_bounds := slope_estimate_of_combined_bounds
  structureProperty := good_primes_lift_holds
  compatibility4 := equivariant_renaming_of_exchange
  transferProperty := level_step_lifting_of_subset
  comparisonProperty2 := iterated_lifting_with_retained_indices
  bounded_filtration_laws := value_context_transfer_reduction
  firstConsequence := value_representation_reduction
  hStageInput := shear_frame_laws_holds
  hBaseStage := paired_representation_reduction
  stepConsequence := paired_weight_shear_reduction
  hStageReduction := profile_renaming_reduction
  secondConsequence := representation_metric_reduction
  extraInput := single_step_contraction_reduction
  hStepStage := bounded_witt_representatives_reduction
  hIntermediateStep := arithmetic_shear_estimate_reduction
  combinedConsequence := integral_representation_reduction
  slope_transfer := disjoint_scale_transfer_reduction
  replicate2 := disjoint_copy_system_of_inputs
  upperBound := upper_length_reduction
  towerBound5 := local_liouville_inequality_holds
  initialInput := layered_chain_index_reduction
  initialAux := layered_chain_shear_reduction
  hInitialConsequence := layered_weight_reduction
  initialStep := supported_weight_extension_reduction
  initialFirstConsequence := bounded_product_expansion_exists
  uniform_integral_group_laws := uniform_integral_group_laws2
  initialExtraConsequence := layered_contraction_reduction
  hLocalShift := chain_contraction_conclusion
  stage_reduction := layered_shear_renaming_reduction
  quartic_height_constant_bounds_holds := midpoint_averaging_reduction
  secondaryConsequence := tower_height_reduction
  hTop11 := tower_estimate_assembly_reduction
  combinedInitialStep := step_scale_estimate_reduction
  secondarySideConsequence := small_shear_displacement_reduction
  combinedInitialConsequence := tower_point_comparison_reduction
  combinedStepConsequence := tower_point_shear_reduction
  initialSideConsequence := exponent_and_renaming_reduction
  auxiliaryStep := shear_transfer_laws
  hWeightedDegree2 := expansion_weighted_stage_reduction
  firstStepConsequence := coordinate_bound_assembly
  hFrameEvaluation := weighted_filtration_data_construction
  linkedConsequence := step_reduction_of_filtration_bounds
  jointInput := reduction_lattice_laws_of_slope
  initialJointConsequence := local_approximation_lattice_laws
  linkedStepConsequence := renamed_filtration_reduction
  jointConclusion := renaming_control_of_stabilizer
  upperBoundConsequence := indicator_perturbation_of_inputs
  corner := rectangle_threshold_reduction
  independentConsequence := bounded_expression_reduction
  jointStepConsequence := stage_value_lower_bound_reduction
  congruence := uniformity_bounds_holds
  liouville := liouville_reduction
  reduction := normalization_to_ideal_reduction
  first_ingredient := expression_atom_bound_holds
  second_ingredient := evaluation_input_reduction
  pairedConsequence := bounded_core_slope_reduction
  hPairedProcess := scaled_shear_nondegenerate_and_translate
  hCombinedIngredients := frame_and_liouville_assembly
  hStageAux := auxiliary_base_statement
  hStageData := recursive_scale_transfer_reduction
  stepOne := frobenius_parameter_bounds
  hPullbackAux2 := parameter_consequence_step
  hCountingStage := frobenius_counting_reduction
  hCombinedStage := parameter_assembly_step
  hPullbackInput := frobenius_height_reduction
  hStepConclusion3 := frobenius_lift_assembly_reduction

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
