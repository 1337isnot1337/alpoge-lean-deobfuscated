/- Reading edition
Combines slope bounds, height transfer, lifting constructions, and parameter estimates
into the bounded slope input and auxiliary parameter estimates.
-/

import P.NumberFields.A.AlmostSuperadditivityAssembly
import P.NumberFields.G.GoodPrimeCountingFilter
import P.NumberFields.L.LogHouseAndLogNormLaws
import P.NumberFields.P.PrimeLogSumsAndGlobalHeightTransfer
import P.NumberFields.B.BlockGramDistanceUpperBounds
import P.NumberFields.F.FiltrationTruncationAndFrameShears
import P.NumberFields.U.UnimodularCoordinateReduction
import P.NumberFields.P.PartialCoordinateShiftProfileBounds
import P.NumberFields.S.ScaledUniformIntegerSumProfiles
import P.NumberFields.C.CommonPrimeRepresentationTransfer
import P.NumberFields.Z.ZeroRepresentationAndDistanceTransfer
import P.NumberFields.B.BoundedIntegerReductionEstimates
import P.NumberFields.F.FramePreservationUnderPairedRowShears
import P.NumberFields.S.SurjectiveModularMapsAndCenteredNorms
import P.NumberFields.I.IndependentPairExchangeAndRenaming
import P.NumberFields.R.RenamingAndSingleLevelLifting
import P.NumberFields.I.IteratedRenamingLevelEstimates
import P.NumberFields.C.CenteredFiltrationDistanceComparison
import P.NumberFields.D.DirectSumFrameRepresentations
import P.NumberFields.C.ConeMetricHalvingEstimate
import P.NumberFields.R.RecursiveScaleCardinalityAndRange
import P.NumberFields.F.FrobeniusModelFromWittHomCounts
import P.NumberFields.L.LiftTransportErrorBounds
import P.NumberFields.B.BasicLiftConstructionAndMonotonicity
import P.NumberFields.N.NonexceptionalScaleAssembly
import P.NumberFields.C.CenteredAveragedLiftEstimatePart2
import P.NumberFields.R.ReplicatedBlockLiftDistanceReduction
import P.NumberFields.S.ScaledSumLiftReduction
import P.NumberFields.I.IntegralBasisHouseEstimates
import P.NumberFields.O.OrderWeightIndicatorIdentities
import P.NumberFields.O.OrderRespectingMatrixInduction
import P.NumberFields.L.LocalRepresentationRowOperations
import P.NumberFields.P.PairedFrameGramAndDistanceBounds
import P.NumberFields.B.BoundedIntegralBlockShears
import P.NumberFields.L.LiftCombineStepEstimatesPart2
import P.NumberFields.P.PrimeSelectionAndTransferBounds
import P.NumberFields.F.FiltrationComparisonFromClosure
import P.NumberFields.C.CutParameterChainStep
import P.NumberFields.O.OrderedLiftEstimateAssembly
import P.NumberFields.P.PrimeSelectionClosureLaws
import P.NumberFields.P.PrimeSelectionLiftCombination
import P.NumberFields.A.AdjacentLevelLiftConstruction
import P.NumberFields.L.LiftIterationSingleCoordinates
import P.NumberFields.O.OrderedLiftSquarefreeMonomialFramesPart2
import P.NumberFields.L.LiftMergeStepWithSubsetCountingPart2
import P.NumberFields.F.FinalLiftByBlockOrderReductionPart2
import P.NumberFields.B.BoundedFiltrationLawsFromTransfer
import P.NumberFields.S.SeparatedRowShearTransfer
import P.NumberFields.S.ShearFrameLaws
import P.NumberFields.R.ReindexedRepresentationTransfer
import P.NumberFields.S.SeparatedDigitPairRepresentation
import P.NumberFields.P.ProfileRenamingAndFreeCoordinateCosts
import P.NumberFields.R.RepresentationMetricReduction
import P.NumberFields.L.LocalityAndSingleStepContraction
import P.NumberFields.B.BoundedWittRepresentativesFromCoordinates
import P.NumberFields.A.ArithmeticShearConstantEstimates
import P.NumberFields.I.IntegralRepresentationDistanceBounds
import P.NumberFields.D.DuplicatedWeightSlopeTransfer
import P.NumberFields.I.IteratedDisjointCopyNormBounds
import P.NumberFields.C.CenteredFiltrationConstrainedValueBound
import P.NumberFields.E.EquivariantActionCompatibility
import P.NumberFields.L.LayeredChainIndexAdmissibleBounds
import P.NumberFields.L.LayeredChainPowerSumShears
import P.NumberFields.L.LayeredWeightGramEstimates
import P.NumberFields.S.SupportedWeightExtensionBounds
import P.NumberFields.B.BoundedProductsFromEntropyProfiles
import P.NumberFields.U.UniformIntegralGroupContractions
import P.NumberFields.P.PartialTransferContractionChain
import P.NumberFields.S.ScaledTowerPointDistanceEstimates
import P.NumberFields.L.LayeredShearRenamingReduction
import P.NumberFields.M.MidpointRenamingPairingBound
import P.NumberFields.T.TowerHeightReductionCore
import P.NumberFields.T.TowerEstimateAssemblyReduction
import P.NumberFields.E.ExpansionWeightedBoundReduction
import P.NumberFields.S.SmallShearDisplacementByRenaming
import P.NumberFields.T.TowerPointComparisonByCentering
import P.NumberFields.T.TowerPointShearReduction
import P.NumberFields.E.ExponentAndRenamingReduction
import P.NumberFields.R.ReductionStabilizerConstruction
import P.NumberFields.L.LayeredFrameRepresentationEstimates
import P.NumberFields.S.StepValueExistenceReduction
import P.NumberFields.B.BoundedFrameEvaluationExistence
import P.NumberFields.S.ShiftedWeightValueSeparation
import P.NumberFields.R.ReductionLatticeDistanceLaws
import P.NumberFields.L.LocalApproximationLatticeLawsPart2
import P.NumberFields.S.ShearedLocalNetworkTransfer
import P.NumberFields.R.RenamingInvarianceAndAtomErrorsPart2
import P.NumberFields.C.CenteredIndicatorPerturbationBoundsPart2
import P.NumberFields.R.RectangleThresholdReductionProof
import P.NumberFields.P.PrimeFrameCoefficientAndNormBounds
import P.NumberFields.S.StageValuesFromLocalApproximation
import P.NumberFields.U.UniformityBoundsAssemblyPart2
import P.NumberFields.L.LiouvilleFromFiltrationBoundsPart2
import P.NumberFields.S.SimultaneousGoodPrimeListBoundsPart2
import P.NumberFields.L.LatticeExpressionAtomCountingPart2
import P.NumberFields.E.EvaluationInputScalingReduction
import P.NumberFields.B.BoundedCoreSlopeAssemblyPart2
import P.NumberFields.P.PairedUnitRowScalingForFrames
import P.NumberFields.L.LatticeEvalCongruenceAndFrameAssemblyPart2
import P.NumberFields.A.AuxiliaryBaseNumericBounds
import P.NumberFields.D.DyadicRescalingParameterBounds
import P.NumberFields.F.FrobeniusParameterBounds
import P.NumberFields.E.EntropyAndPrimeParameterBoundsPart2
import P.NumberFields.F.FrobeniusCountingErrorEstimates
import P.NumberFields.P.ParameterAssemblyStep
import P.NumberFields.F.FrobeniusHeightViaTwentiethRootsPart2
import P.NumberFields.F.FrobeniusLiftErrorAssemblyPart2

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

theorem bounded_slope_input : SlopeAndTransferHypotheses where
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
  hTransferInput := equivariant_renaming_transfer
  level_step_of_indep_and_displacement := level_step_lifting
  hTransfer := iterated_level_lifting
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
  hFinalOrder := lift_final_step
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
