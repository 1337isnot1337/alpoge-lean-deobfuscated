/- Reading edition
Combines slope bounds, height transfer, lifting constructions, and parameter estimates
into the bounded slope input and auxiliary parameter estimates.
-/

import P.NumberFields.A.AlmostSuperadditivityAssemblyPart2
import P.NumberFields.G.GoodPrimeCountingFilterPart3
import P.NumberFields.L.LogHouseAndLogNormLawsPart3
import P.NumberFields.P.PrimeLogSumsAndGlobalHeightTransferPart3
import P.NumberFields.B.BlockGramDistanceUpperBoundsPart3
import P.NumberFields.F.FiltrationTruncationAndFrameShearsPart3
import P.NumberFields.U.UnimodularCoordinateReductionPart3
import P.NumberFields.P.PartialCoordinateShiftProfileBoundsPart3
import P.NumberFields.S.ScaledUniformIntegerSumProfilesPart3
import P.NumberFields.C.CommonPrimeRepresentationTransferPart3
import P.NumberFields.Z.ZeroRepresentationAndDistanceTransferPart3
import P.NumberFields.B.BoundedIntegerReductionEstimatesPart3
import P.NumberFields.F.FramePreservationUnderPairedRowShearsPart3
import P.NumberFields.S.SurjectiveModularMapsAndCenteredNormsPart3
import P.NumberFields.I.IndependentPairExchangeAndRenamingPart3
import P.NumberFields.R.RenamingAndSingleLevelLiftingPart3
import P.NumberFields.I.IteratedRenamingLevelEstimatesPart2
import P.NumberFields.C.CenteredFiltrationDistanceComparisonPart3
import P.NumberFields.D.DirectSumFrameRepresentationsPart3
import P.NumberFields.C.ConeMetricHalvingEstimatePart3
import P.NumberFields.R.RecursiveScaleCardinalityAndRangePart3
import P.NumberFields.F.FrobeniusModelFromWittHomCountsPart3
import P.NumberFields.L.LiftTransportErrorBoundsPart3
import P.NumberFields.B.BasicLiftConstructionAndMonotonicityPart3
import P.NumberFields.N.NonexceptionalScaleAssemblyPart3
import P.NumberFields.C.CenteredAveragedLiftEstimatePart4
import P.NumberFields.R.ReplicatedBlockLiftDistanceReductionPart3
import P.NumberFields.S.ScaledSumLiftReductionPart3
import P.NumberFields.I.IntegralBasisHouseEstimatesPart2
import P.NumberFields.O.OrderWeightIndicatorIdentitiesPart3
import P.NumberFields.O.OrderRespectingMatrixInductionPart3
import P.NumberFields.L.LocalRepresentationRowOperationsPart3
import P.NumberFields.P.PairedFrameGramAndDistanceBoundsPart3
import P.NumberFields.B.BoundedIntegralBlockShearsPart3
import P.NumberFields.L.LiftCombineStepEstimatesPart4
import P.NumberFields.P.PrimeSelectionAndTransferBoundsPart3
import P.NumberFields.F.FiltrationComparisonFromClosurePart3
import P.NumberFields.C.CutParameterChainStepPart3
import P.NumberFields.O.OrderedLiftEstimateAssemblyPart3
import P.NumberFields.P.PrimeSelectionClosureLawsPart3
import P.NumberFields.P.PrimeSelectionLiftCombinationPart3
import P.NumberFields.A.AdjacentLevelLiftConstructionPart3
import P.NumberFields.L.LiftIterationSingleCoordinatesPart3
import P.NumberFields.O.OrderedLiftSquarefreeMonomialFramesPart4
import P.NumberFields.L.LiftMergeStepWithSubsetCountingPart3
import P.NumberFields.F.FinalLiftByBlockOrderReductionPart3
import P.NumberFields.B.BoundedFiltrationLawsFromTransferPart3
import P.NumberFields.S.SeparatedRowShearTransferPart3
import P.NumberFields.S.ShearFrameLawsPart2
import P.NumberFields.R.ReindexedRepresentationTransferPart3
import P.NumberFields.S.SeparatedDigitPairRepresentationPart3
import P.NumberFields.P.ProfileRenamingAndFreeCoordinateCostsPart2
import P.NumberFields.R.RepresentationMetricReductionPart3
import P.NumberFields.L.LocalityAndSingleStepContractionPart3
import P.NumberFields.B.BoundedWittRepresentativesFromCoordinatesPart2
import P.NumberFields.A.ArithmeticShearConstantEstimatesPart3
import P.NumberFields.I.IntegralRepresentationDistanceBoundsPart2
import P.NumberFields.D.DuplicatedWeightSlopeTransferPart2
import P.NumberFields.I.IteratedDisjointCopyNormBoundsPart2
import P.NumberFields.C.CenteredFiltrationConstrainedValueBoundPart3
import P.NumberFields.E.EquivariantActionCompatibilityPart3
import P.NumberFields.L.LayeredChainIndexAdmissibleBoundsPart2
import P.NumberFields.L.LayeredChainPowerSumShearsPart2
import P.NumberFields.L.LayeredWeightGramEstimatesPart2
import P.NumberFields.S.SupportedWeightExtensionBoundsPart2
import P.NumberFields.B.BoundedProductsFromEntropyProfilesPart2
import P.NumberFields.U.UniformIntegralGroupContractionsPart3
import P.NumberFields.P.PartialTransferContractionChainPart2
import P.NumberFields.S.ScaledTowerPointDistanceEstimatesPart3
import P.NumberFields.L.LayeredShearRenamingReductionPart2
import P.NumberFields.M.MidpointRenamingPairingBoundPart3
import P.NumberFields.T.TowerHeightReductionCorePart3
import P.NumberFields.T.TowerEstimateAssemblyReductionPart2
import P.NumberFields.E.ExpansionWeightedBoundReductionPart2
import P.NumberFields.S.SmallShearDisplacementByRenamingPart3
import P.NumberFields.T.TowerPointComparisonByCenteringPart3
import P.NumberFields.T.TowerPointShearReductionPart2
import P.NumberFields.E.ExponentAndRenamingReductionPart2
import P.NumberFields.R.ReductionStabilizerConstructionPart3
import P.NumberFields.L.LayeredFrameRepresentationEstimatesPart3
import P.NumberFields.S.StepValueExistenceReductionPart3
import P.NumberFields.B.BoundedFrameEvaluationExistencePart3
import P.NumberFields.S.ShiftedWeightValueSeparationPart3
import P.NumberFields.R.ReductionLatticeDistanceLawsPart3
import P.NumberFields.L.LocalApproximationLatticeLawsPart4
import P.NumberFields.S.ShearedLocalNetworkTransferPart3
import P.NumberFields.R.RenamingInvarianceAndAtomErrorsPart4
import P.NumberFields.C.CenteredIndicatorPerturbationBoundsPart4
import P.NumberFields.R.RectangleThresholdReductionProofPart3
import P.NumberFields.P.PrimeFrameCoefficientAndNormBoundsPart3
import P.NumberFields.S.StageValuesFromLocalApproximationPart3
import P.NumberFields.U.UniformityBoundsAssemblyPart3
import P.NumberFields.L.LiouvilleFromFiltrationBoundsPart4
import P.NumberFields.S.SimultaneousGoodPrimeListBoundsPart4
import P.NumberFields.L.LatticeExpressionAtomCountingPart4
import P.NumberFields.E.EvaluationInputScalingReductionPart2
import P.NumberFields.B.BoundedCoreSlopeAssemblyPart4
import P.NumberFields.P.PairedUnitRowScalingForFramesPart3
import P.NumberFields.L.LatticeEvalCongruenceAndFrameAssemblyPart4
import P.NumberFields.A.AuxiliaryBaseNumericBoundsPart2
import P.NumberFields.D.DyadicRescalingParameterBoundsPart2
import P.NumberFields.F.FrobeniusParameterBoundsPart2
import P.NumberFields.E.EntropyAndPrimeParameterBoundsPart4
import P.NumberFields.F.FrobeniusCountingErrorEstimatesPart3
import P.NumberFields.P.ParameterAssemblyStepPart2
import P.NumberFields.F.FrobeniusHeightViaTwentiethRootsPart4
import P.NumberFields.F.FrobeniusLiftErrorAssemblyPart4

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

theorem reductionAxioms_holds : SlopeAndTransferHypotheses where
  inputAux := good_primes_filter_holds
  baseBound10 := log_house_laws_hold
  transfer := global_height_reduction
  modelSetup := block_gram_distance_bounds
  modelPointGeometry := model_point_geometry
  frameApproximation2 := coordinate_change_holds
  slopeBase := coordinate_shift_profile_estimates
  slopeAux := scaled_sum_profile_estimates
  localShift := common_prime_transfer
  geometryStep := representation_distance_transfer
  genericFiberReduction := bounded_integer_reduction_estimate
  intermediateOrder := row_shear_reduction
  transferStep4 := modular_input_estimates
  displacement := equivariant_renaming_transfer
  level_step_of_indep_and_displacement := level_step_lifting
  transferAux := iterated_level_lifting
  midpoint := busemann_dist_estimate
  slopeEstimate2 := local_approx_sum_holds
  baseInput12 := cone_halving_distance_bound
  preliminaryHeights := preliminary_bounds_holds
  intervalModel2 := heights_combination_holds

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  finish := lift_transfer_of_inputs
  slopeChain := basic_lift_properties_of_inputs
  transferStep3 := scale_assembly_reduction
  intermediate := centered_lift_estimate
  finalStep2 := lift_distance_reduction
  stepFinish := scaled_sum_lift_reduction
  stepEstimate3 := integral_basis_consequence
  stepLimit := order_weight_identities
  exponentStep := weight_vector_gram_consequence
  swapAt := local_row_operations_of_inputs
  tensorBound2 := frame_gram_order_step
  stepAux := bounded_block_shear_of_base
  exponentOrderStep := lift_combine_step
  transferBound2 := transfer_bound_step
  stepPrelim := local_proximity_estimate
  slopeTransferStep := long_chain_step
  slopePrelim := shear_chain_step
  orderStep := prime_selection_closure_laws
  chainStep3 := lift_combination_step
  finishStep := lift_doubling_step_holds
  pairedProcess := lift_iteration_step
  pairStep2 := ordered_lift_step
  sumBound4 := lift_merge_step
  filtrationLaws := lift_final_step
  bounded_filtration_laws := value_context_transfer_reduction
  valueRep := value_representation_reduction
  representationInput := shear_frame_laws_holds
  pairedRep := paired_representation_reduction
  contractionLaws := paired_weight_shear_reduction
  slopeControlStep := profile_renaming_reduction
  orderBound3 := representation_metric_reduction
  contraction3 := single_step_contraction_reduction
  expansionInput2 := bounded_witt_representatives_reduction
  slopeStep := arithmetic_shear_estimate_reduction
  integralRep2 := integral_representation_reduction
  filtrationStep2 := disjoint_scale_transfer_reduction
  replicate2 := disjoint_copy_system_of_inputs
  upperBound := upper_length_reduction
  initialData10 := local_liouville_inequality_holds
  chainIndexLaws := layered_chain_index_reduction
  projection3 := layered_chain_shear_reduction
  layeredWeight := layered_weight_reduction
  firstStep := supported_weight_extension_reduction
  productExpansion := bounded_product_expansion_exists
  uniform_integral_group_laws := uniform_integral_group_laws2
  layeredContraction := layered_contraction_reduction
  chainContraction := chain_contraction_conclusion
  degreeBound26 := layered_shear_renaming_reduction
  midpointBound := midpoint_averaging_reduction
  towerHeight := tower_height_reduction
  towerEstimate := tower_estimate_assembly_reduction
  weightedLowerBound := step_scale_estimate_reduction
  frameBound := small_shear_displacement_reduction
  towerComparison := tower_point_comparison_reduction
  shearDisplacement := tower_point_shear_reduction
  independence2 := exponent_and_renaming_reduction
  stabilizerLaws2 := shear_transfer_laws
  degreeLower := expansion_weighted_stage_reduction
  uniformInput := coordinate_bound_assembly
  frameExistence3 := weighted_filtration_data_construction
  scaledReduction2 := step_reduction_of_filtration_bounds
  jointInput := reduction_lattice_laws_of_slope
  localLattice2 := local_approximation_lattice_laws
  frameEvaluation := renamed_filtration_reduction
  renamingControl := renaming_control_of_stabilizer
  towerBound8 := indicator_perturbation_of_inputs
  corner := rectangle_threshold_reduction
  pairComparison := bounded_expression_reduction
  stageLowerBound := stage_value_lower_bound_reduction
  congruence := uniformity_bounds_holds
  liouville := liouville_reduction
  reduction := normalization_to_ideal_reduction
  atomBound := expression_atom_bound_holds
  evaluationInput := evaluation_input_reduction
  pairedConsequence := bounded_core_slope_reduction
  pairedProcess2 := scaled_shear_nondegenerate_and_translate
  finalConclusion := frame_and_liouville_assembly
  chartBounds := auxiliary_base_statement
  chartSize := recursive_scale_transfer_reduction
  frameReduction2 := frobenius_parameter_bounds
  presentation2 := parameter_consequence_step
  auxSizes := frobenius_counting_reduction
  liftCondition := parameter_assembly_step
  stepCorner := frobenius_height_reduction
  stageInput := frobenius_lift_assembly_reduction

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
