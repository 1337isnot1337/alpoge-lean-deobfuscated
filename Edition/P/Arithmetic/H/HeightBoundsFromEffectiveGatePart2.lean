/- Reading edition
Packages rational extension and rational place results into two prerequisite structures
and combines them with an effective hypothesis to establish height bounds.
-/

import P.Vojta.A.AckermannArithmeticHeightThreshold
import P.Arithmetic.E.EffectiveAbcFromExplicitVanishingBounds
import P.Arithmetic.N.NumberFieldVanishingReductionAssembly
import P.Vojta.I.ImportedBaseBoundGrowth
import P.Arithmetic.C.CountingPrerequisitesAssembly
import P.Vojta.A.AdmissibleSpecializationGrowthTransfer
import P.Vojta.R.ResidueHeightBoundsFromBoxEstimates
import P.Vojta.V.VolumeExcessRankInduction
import P.Vojta.C.CoordinateRowBoundsFromVolumeInductionPart2
import P.Vojta.U.UniformGrowthForCoordinateRowBounds
import P.Vojta.F.FourfoldGrowthLiftInputAssembly
import P.Vojta.R.RationalExtensionPrinciplesPart2
import P.Vojta.H.HeightTransferStatementBundlePart2
import P.Arithmetic.A.AuxiliaryParameterEstimateAssemblyPart3
import P.Vojta.C.ChartSolutionStatementBundle
import P.Vojta.C.ChartSolutionHeightImplications

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly
open ArithmeticCore.V.HeightBounds3

theorem rational_extension_prerequisites : LocalEstimatePrerequisites where
  mono := specialization_growth_transfer
  values := place_properties_of_box_estimates
  lift := RationalExtensions.regular_system_lift_holds
  cut := RationalExtensions.regular_system_variable_elimination
  chart2 := RationalExtensions.pair_extension_of_regular_lift
  next := RationalExtensions.pair_reduction_of_variable_elimination
  kernel := RationalExtensions.bounded_kernel_vector_of_quotient_height
  relative := RationalExtensions.coordinate_relation_of_kernel_bound
  push := RationalExtensions.relation_transfer_of_coordinate_bound
  alg_of_size_finite_card_le2 := HeightTransfer2.alg_of_size_count_of_lift
  root := HeightTransfer2.heightTransfer_holds
  minpoly := HeightTransfer2.minpoly_size_of_box_estimates
  hAlgebraic2 := HeightTransfer2.algebraic_derivative_growth_reduction
  factor := HeightTransfer2.bounded_factorization_of_root_bound
  simple := HeightTransfer2.root_size_statement_holds
  extend := HeightTransfer2.transfer_statement_holds
  transfer := HeightTransfer2.valuation_to_absolute_value_reduction
  hWeightRelation2 := HeightTransfer2.exists_maximizing_tuple
  exists_relation_nonzero_residue := HeightTransfer2.frame_statement_holds
  expansion := HeightTransfer2.combined_statement_holds
  pivot := RationalPlaces.IsChartSolution.pivot_normalization
  bounds2 := RationalPlaces.IsChartSolution.determinant_bounds
  productFormula := RationalPlaces.IsChartSolution.product_formula_sum
  heightBound9 := RationalPlaces.IsChartSolution.bounded_derivation_facts
  limitData := RationalPlaces.IsChartSolution.local_volume_facts
  symmetricTowerExcess := RationalPlaces.IsChartSolution.volume_transfer
  jacobianMatrix := RationalPlaces.IsChartSolution.bracket_basis_existence
  auxiliary_structure_of_components := RationalPlaces.IsChartSolution.contact_approximation_reduction_holds
  level := RationalPlaces.IsChartSolution.represents_few_optimal
  dichotomy := RationalPlaces.IsChartSolution.small_combination_or_row_transform_holds
  commuting := PreliminaryHeightHypotheses.IsChartSolution.lift_of_expansion_and_residues
  wronskian := PreliminaryHeightHypotheses.IsChartSolution.auxiliary_implication
  cmFieldPropertiesProof := PreliminaryHeightHypotheses.IsChartSolution.unit_step_chart_condition
  support6 := PreliminaryHeightHypotheses.IsChartSolution.lift_of_expansion_and_step_condition
  degree := PreliminaryHeightHypotheses.IsChartSolution.lift_chart_condition
  siegelProof := PreliminaryHeightHypotheses.IsChartSolution.lift_residue_condition
  edges2 := PreliminaryHeightHypotheses.IsChartSolution.lift_of_rational_place_bounds
  unitEdge := PreliminaryHeightHypotheses.IsChartSolution.place_bound_of_volume_limit
  leading := PreliminaryHeightHypotheses.IsChartSolution.val_iterated_derivation_expansion
  order := PreliminaryHeightHypotheses.IsChartSolution.lift_of_iterated_derivation_expansion
  preliminary_hypotheses := PreliminaryHeightHypotheses.IsChartSolution.combine_unit_step_conditions
  hDualDerivations := PreliminaryHeightHypotheses.IsChartSolution.lift_of_basis_and_expansion
  split := PreliminaryHeightHypotheses.IsChartSolution.lift_of_derivation_expansion
  gate := PreliminaryHeightHypotheses.IsChartSolution.compatibility_of_dual_and_embedding
  quotient := PreliminaryHeightHypotheses.IsChartSolution.combine_lifted_derivation_conditions
  space := PreliminaryHeightHypotheses.IsChartSolution.global_height_bound_reduction_holds
  expTower := Compatibility.compatibility_statement_holds
  residue2 := Compatibility.size_comparison_of_derivation_extension
  sum := Compatibility.place_log_bound_of_kernel_expansions

theorem rational_place_prerequisites : GlobalReductionPrerequisites where
  level := RationalExtensions.extension_or_reduction_assembly
  adjoin := RationalExtensions.rationalExtensionByDescent_holds
  curve := RationalPlaces.IsChartSolution.derivation_frame_extension_reduction_holds
  height := RationalPlaces.IsChartSolution.height_combination
  mono := RationalPlaces.IsChartSolution.volume_excess_subset
  step := RationalPlaces.IsChartSolution.volume_excess_rank_reduction
  symmetricTowerExcess := volume_excess_induction_step
  free := row_transform_of_volume_induction
  diagonalIteratedJump := uniform_row_transform_growth
  pole := Compatibility.row_transfer_of_two_stage_lift
  expTower := Compatibility.cutoff_reduction_holds
  base := RationalExtensions.universal_admissible_point
  minpoly := Compatibility.minpoly_coefficient_height_bound
  charts := Compatibility.exceptional_of_large_tangent_score_holds
  frames := Compatibility.tangent_height_bound_of_estimates
  quot := Compatibility.quotient_tangent_bound_of_lift
  pairing_radical_bound := Compatibility.nonexceptional_height_bound_holds
  field := Compatibility.pair_place_sum_of_tangent_sum
  transition2 := Compatibility.pair_height_bound_holds
  periodBounds_simplify := Compatibility.bound_of_compatible_derivation_basis

theorem height_bounds_of_effective_gate (gate : ArithmeticCore.V.Vojta.ModelRelationOfPrimeSelection) : CombinedArithmeticBounds heightThreshold5 :=
  combined_bounds_at_height_threshold2 readCoordinate rational_extension_prerequisites rational_place_prerequisites ArithmeticCore.V.Vojta.baseBound_properties (inputs_of_fourfold_lift gate) uniform_integer_vanishing
    number_field_vanishing_reduction

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly
