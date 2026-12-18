/- Reading edition
Collects transfer results and other auxiliary estimates into the input and proof
structures used in the bounded slope argument.
-/

import P.NumberFields.A.AlmostSuperadditivityAssemblyAltLevel
import P.NumberFields.I.IntegerCoordinateChanges
import P.NumberFields.S.SlopeReductionAndMetricFoundations
import P.NumberFields.F.FrameShearsAndModelPointGeometry
import P.NumberFields.P.ProfileShiftsAndArithmeticReduction
import P.NumberFields.M.ModularMapsAndIteratedLevelLifting
import P.NumberFields.B.BusemannAndAveragedLiftBounds
import P.NumberFields.L.LiftErrorBoundsAndOrderWeights
import P.NumberFields.S.ScaledSumLiftAndIntegralBasis
import P.NumberFields.C.CenteredAveragedLiftEstimate
import P.NumberFields.B.BlockShiftsAndLiftDistanceBounds
import P.NumberFields.O.OrderedTransvectionMatrixInduction
import P.NumberFields.L.LocalRowOperationsAndBlockShears
import P.NumberFields.A.AdjacentOrderFrameGeometry
import P.NumberFields.L.LiftCombineStepEstimates
import P.NumberFields.T.TransferBoundPrimeSelection
import P.NumberFields.C.CutParameterChainStepCopy
import P.NumberFields.S.ShearChainAndLiftOrderSteps
import P.NumberFields.L.LiftCombinationAndWittRepresentatives
import P.NumberFields.A.AdjacentLevelLiftBounds
import P.NumberFields.F.FiltrationApproximationAndLiftIteration
import P.NumberFields.O.OrderedLiftSquarefreeMonomialFrames
import P.NumberFields.L.LiftMergeStepWithSubsetCounting
import P.NumberFields.F.FinalLiftByBlockOrderReduction
import P.NumberFields.R.RowShearsAndPairedRepresentations
import P.NumberFields.R.RepresentationMetricsAndChainShears
import P.NumberFields.D.DisjointCopyDoublingIteration
import P.NumberFields.R.RectangleThresholdNetworkReduction
import P.NumberFields.B.BlockGramBoundsForLayeredWeights
import P.NumberFields.W.WeightExtensionAndTowerPointComparison
import P.NumberFields.U.UniformIntegralGroupTransfer
import P.NumberFields.T.TowerHeightAndMidpointReduction
import P.NumberFields.T.TowerFiltrationAndShearEstimates
import P.NumberFields.S.ShearTransferAndCoordinateAssembly
import P.NumberFields.W.WeightedFiltrationReductionEstimates
import P.NumberFields.L.LocalApproximationLatticeLaws
import P.NumberFields.R.RenamingInvarianceAndAtomErrors
import P.NumberFields.C.CenteredIndicatorPerturbationBounds
import P.NumberFields.S.StageValuesAndRecursiveScaleTransfer
import P.NumberFields.U.UniformityBoundsAssembly
import P.NumberFields.L.LiouvilleFromFiltrationBounds
import P.NumberFields.S.SimultaneousGoodPrimeListBounds
import P.NumberFields.L.LatticeExpressionAtomCounting
import P.NumberFields.B.BoundedCoreSlopeAssembly
import P.NumberFields.L.LatticeEvalCongruenceAndFrameAssembly
import P.NumberFields.A.AuxiliaryBaseNumericBoundsCopy
import P.NumberFields.F.FrobeniusParametersAndCounting
import P.NumberFields.E.EntropyAndPrimeParameterBounds
import P.NumberFields.F.FrobeniusHeightViaTwentiethRoots
import P.NumberFields.F.FrobeniusLiftErrorAssembly

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

theorem bounded_slope_input : SlopeAndTransferHypotheses where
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

theorem frame_slope_reduction_steps : FrameSlopeReductionSteps where
  finish := lift_transfer_of_inputs
  slopeChain := basic_lift_properties_of_inputs
  hTransferStage := scale_assembly_reduction
  hSlopeFinish2 := centered_lift_estimate
  finalStep2 := lift_distance_reduction
  stepFinish := scaled_sum_lift_reduction
  stepEstimate3 := integral_basis_consequence
  stepLimit := order_weight_identities
  exponentStep := weight_vector_gram_consequence
  swapAt := local_row_operations_of_inputs
  tensorBound2 := frame_gram_order_step
  stepAux := bounded_block_shear_of_base
  hStartStep := lift_combine_step
  hSlopeChain := transfer_bound_step
  hInitialStage := local_proximity_estimate
  slopeTransferStep := long_chain_step
  slopePrelim := shear_chain_step
  hFinishStage := prime_selection_closure_laws
  chainStep3 := lift_combination_step
  finishStep := lift_doubling_step_holds
  pairedProcess := lift_iteration_step
  pairStep2 := ordered_lift_step
  hCombinedStep4 := lift_merge_step
  filtrationLaws := lift_final_step
  hTransfer72 := value_context_transfer_reduction
  hStageTransfer2 := value_representation_reduction
  representationInput := shear_frame_laws_holds
  pairedRep := paired_representation_reduction
  hReductionInput8 := paired_weight_shear_reduction
  slopeControlStep := profile_renaming_reduction
  preAux := representation_metric_reduction
  hSetup34 := single_step_contraction_reduction
  expansionInput2 := bounded_witt_representatives_reduction
  slopeStep := arithmetic_shear_estimate_reduction
  hIntegralRep := integral_representation_reduction
  filtrationStep2 := disjoint_scale_transfer_reduction
  replicate2 := disjoint_copy_system_of_inputs
  upperBound := upper_length_reduction
  hPrelim5 := local_liouville_inequality_holds
  hInitialBound8 := layered_chain_index_reduction
  hInputBound6 := layered_chain_shear_reduction
  hAuxInput21 := layered_weight_reduction
  hLiftStage := supported_weight_extension_reduction
  hBaseStep11 := bounded_product_expansion_exists
  hRepresentation14 := uniform_integral_group_laws2
  hSetupBound2 := layered_contraction_reduction
  hMainBound14 := chain_contraction_conclusion
  hMidStage := layered_shear_renaming_reduction
  midpointBound := midpoint_averaging_reduction
  hMidBound4 := tower_height_reduction
  hCornerStage := tower_estimate_assembly_reduction
  hLiftBound12 := step_scale_estimate_reduction
  hHeightBound72 := small_shear_displacement_reduction
  hHeightStage2 := tower_point_comparison_reduction
  hStageBound7 := tower_point_shear_reduction
  hDegreeStage := exponent_and_renaming_reduction
  hSlopeBound3 := shear_transfer_laws
  hBaseLift2 := expansion_weighted_stage_reduction
  hBaseBound15 := coordinate_bound_assembly
  hDescent16 := weighted_filtration_data_construction
  hSlopeTransfer2 := step_reduction_of_filtration_bounds
  hAuxStage := reduction_lattice_laws_of_slope
  hInputStage := local_approximation_lattice_laws
  hCompareStage := renamed_filtration_reduction
  hUpperStep := renaming_control_of_stabilizer
  hUpperStage := indicator_perturbation_of_inputs
  corner := rectangle_threshold_reduction
  hUpperInput := bounded_expression_reduction
  hCongruenceInput := stage_value_lower_bound_reduction
  congruence := uniformity_bounds_holds
  liouville := liouville_reduction
  reduction := normalization_to_ideal_reduction
  hOrderBase4 := expression_atom_bound_holds
  hPrelimBound2 := evaluation_input_reduction
  pairedConsequence := bounded_core_slope_reduction
  hStageCheck := paired_process_existence_reduction
  hFinalStep15 := frame_and_liouville_assembly
  chartBounds := auxiliary_base_statement
  chartSize := recursive_scale_transfer_reduction
  hCountBase := frobenius_parameter_bounds
  presentation2 := parameter_consequence_step
  auxSizes := frobenius_counting_reduction
  liftCondition := parameter_assembly_step
  hOrderStep3 := frobenius_height_reduction
  hOrderStage := frobenius_lift_assembly_reduction

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
