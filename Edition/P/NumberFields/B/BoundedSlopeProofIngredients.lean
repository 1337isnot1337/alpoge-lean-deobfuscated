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
  hPairedProcess := paired_process_existence_reduction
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
