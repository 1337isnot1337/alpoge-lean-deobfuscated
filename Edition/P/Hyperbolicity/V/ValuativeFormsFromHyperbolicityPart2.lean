/- Reading edition
Assembles auxiliary estimates and model existence to obtain valuative forms from
projective constancy of entire curves or disc chain separation outside a hypersurface.
-/

import R.AdditionalResults.R.ResolutionOfSingularitiesCharZero
import P.Hyperbolicity.J.JointValuativeFormsCriteria
import P.Hyperbolicity.M.ModelOfProjectiveVariety
import P.Hyperbolicity.H.HermitianLeviFormCalculus
import P.Hyperbolicity.U.UnitDiscPolarIntegralFormulas
import P.Hyperbolicity.H.HolomorphicPointwiseAndCompactnessBounds
import P.Hyperbolicity.L.LeviConditionImplicationPart2
import P.Hyperbolicity.R.RotationInvariantMollifierConstruction
import P.Hyperbolicity.S.SubMeanValueFromTestFunctions
import P.Hyperbolicity.M.MollificationAndLeviTraceBounds
import P.Hyperbolicity.H.HermitianEigenvalueLowerBound
import P.Hyperbolicity.L.LeviTraceBoundsUnderRegularization
import P.Hyperbolicity.U.UniformExponentialIntegralBounds
import P.Hyperbolicity.W.WeightedLeviIntegralEstimatePart2
import P.Hyperbolicity.W.WeakWeightedLeviEstimatesByMollification
import P.Hyperbolicity.W.WeakDbarSolutionsAreSmooth
import P.Hyperbolicity.W.WeightedTestFunctionDuality
import P.Hyperbolicity.S.SmoothBoundaryWeightsAndCutoffs
import P.Hyperbolicity.W.WeightedHolomorphicApproximationBounds
import P.Hyperbolicity.D.DimensionDependentMixedLeviEstimate
import P.Hyperbolicity.G.GramDeterminantsAndProjectiveFormsPart2
import P.Hyperbolicity.W.WeightedDbarGaussianEstimate
import P.Hyperbolicity.D.DensePackingDuplicate
import P.Hyperbolicity.W.WeightedCutoffMassEstimatesPart2
import P.Hyperbolicity.S.SmoothWeightComparisonDuplicate
import P.Hyperbolicity.Q.QuantitativeLocalFiberChartsPart2
import P.Hyperbolicity.N.NormalizedEquationAndNearbyRoots
import P.Hyperbolicity.W.WeightedIntegralComparisonOnFibers
import P.Hyperbolicity.F.FiberInterpolationAndPolynomialExtensionPart2
import P.Hyperbolicity.I.IndependentWeightedTestFunctionsPart2
import P.Hyperbolicity.W.WeightedPointwiseBoundsOnPeriodCharts
import P.Hyperbolicity.P.PeriodPolynomialGrowthEstimates
import P.Hyperbolicity.C.ConeUnitSliceAndTangentFrames
import P.Hyperbolicity.C.ConeMetricFromTangentMinors
import P.Hyperbolicity.T.TripleFormBoundStep
import P.Hyperbolicity.D.DiscCenterDerivativeEnergyBound
import P.Hyperbolicity.D.DiscRescalingAndFunctionalVariation
import P.Hyperbolicity.D.DiscAlgebraApproximationAndInversion
import P.Hyperbolicity.T.TrivializingIdempotentFamiliesOnDisk
import P.Hyperbolicity.R.RegularTangentProjectionsAlongDiscs
import P.Hyperbolicity.P.PenalizedExtremalDiscRegularity
import P.Hyperbolicity.M.MaximizingDiscRegularity
import P.Hyperbolicity.A.AnalyticCircleDecomposition
import P.Hyperbolicity.A.AnalyticMatrixFactorizationPart2
import P.Hyperbolicity.A.AnalyticDiscBoundaryNormalization
import P.Hyperbolicity.C.ConeFrameWitnessStability
import P.Hyperbolicity.P.PolynomialTangentMatrixCertificatesPart2
import P.Hyperbolicity.L.LeviBoundsForLogQuadraticForms
import P.Hyperbolicity.D.DiscEnergyAndHomogeneousCertificates
import P.Hyperbolicity.L.LocalInversionOfConeCoordinates
import P.Hyperbolicity.C.ConeDiscDeformationViaDualFrames
import P.Hyperbolicity.D.DiscFramePerturbationStep
import P.Hyperbolicity.D.DiscEnergySecondVariationBoundPart2
import P.Hyperbolicity.A.AnalyticDiscContinuityAndBoundsPart2
import P.Hyperbolicity.L.LogConeAssemblyStep
import P.Hyperbolicity.D.DiscRestrictionAndLogarithmicErrors
import P.Hyperbolicity.G.GenericInvariantConePerturbations
import P.Hyperbolicity.S.SoftplusSmoothingOfAdmissibleWeights
import P.Hyperbolicity.P.ProjectiveStrictMinorantConstruction
import P.Hyperbolicity.I.InvariantExtensionAlongAnalyticCharts
import P.Hyperbolicity.C.CorrectedEnvelopeUpperTestComparison
import P.Hyperbolicity.P.PuncturedConeProjectiveDerivativeBounds
import P.Hyperbolicity.H.HomogeneousMapProjectiveGrowth
import P.Hyperbolicity.A.AnalyticFramesAndExtensionEstimates
import P.Hyperbolicity.A.AnalyticPeriodGraphEvaluation
import P.Hyperbolicity.P.ProjectiveGaugeDiscDerivativeBounds
import P.Hyperbolicity.P.ProjectiveModelChartRealization
import P.Hyperbolicity.M.ModelChartIdealGeneration
import P.Hyperbolicity.R.RefinedModelChartsDuplicate
import P.Hyperbolicity.M.ModelSchemeRealization
import P.Hyperbolicity.E.EulerGradientsAndLeftExtension
import P.Hyperbolicity.H.HomogeneousCoordinatesForBirationalModels
import P.Hyperbolicity.V.ValuativeDominationAndTranscendenceBasesPart2
import P.Hyperbolicity.D.DerivationFramesAndNonzeroMinorsPart2
import P.Hyperbolicity.V.ValuativePartnerForms
import P.Hyperbolicity.V.ValuationDominationPolynomialCriterionPart2
import P.Hyperbolicity.T.TranscendenceDegreeStep
import P.Hyperbolicity.P.PrimitiveElementsAndPeriodRepresentations
import P.Hyperbolicity.P.PolynomialDerivationsAndAnalyticBranchesPart2
import P.Hyperbolicity.V.ValuativeDominationEvaluationBoundPart2
import P.Hyperbolicity.C.ComplexPointApproximationOffZeroLoci
import P.Hyperbolicity.I.InterpolationContradictionDuplicate
import P.Hyperbolicity.T.TerminalPointwiseAssemblyPart2
import P.Hyperbolicity.H.HomogeneousDecayEvaluationHomomorphismsPart2
import P.Hyperbolicity.W.WeightedPolynomialSectionDescentPart2
import P.Hyperbolicity.S.SectionRatioInfimumAndLocalDiscBounds
import P.Hyperbolicity.V.ValuativeFormsFromModelCoordinates

namespace ArithmeticCore.Hyperbolic2

theorem exists_resolution_datum : ∃ R : SchemeGeometry.ResolutionRule.{0}, SchemeGeometry.isStrongResolution R :=
  SchemeGeometry.global_resolution_exists.imp fun _ h => h.1

theorem hyperbolicity_proof_steps : HyperbolicityProofSteps where
  base20 := levi_calculus_base
  secondaryInput := disc_integral_formulas
  pointwiseInput := holomorphic_pointwise_input
  baseConsequence := levi_condition_implication
  convolve := mollifier_existence_and_properties
  independentInput2 := sub_mean_value_of_test_condition
  base_with_independent_input := mollification_levi_trace_bound
  common_consequence := levi_eigenvalue_lower_bound
  left_base_condition := regularized_levi_trace_bound_step
  right_base_condition := combine_exp_integral_radius_bounds
  auxiliaryInput2 := weighted_levi_integral_estimate
  baseWithAuxiliary := weak_weighted_estimate_by_mollifying
  pointwiseConsequence2 := weak_dbar_closed_regularity
  combined_auxiliary_condition := weighted_test_duality_step
  auxiliary_consequence := weighted_sublevel_construction
  intermediate_condition := weighted_approximation_exhaustion_step
  paired_input_condition := paired_input_of_mixed_hessian_bound
  gramExistence := initial_condition_of_base
  combined_intermediate_condition := weighted_l2_estimate_assembly
  additionalInput := positive_measure_dense_packing
  joint_base_consequence := weighted_cutoff_construction_step
  comparisonInput := weight_comparison_smooth_shift
  exists_local_sheets_of_covering := common_pointwise_input
  baseComparison := base_comparison_of_root_estimates
  intermediate_comparison := intermediate_comparison_of_inputs
  paired_pointwise_condition := polynomial_extension_by_interpolation
  joint_comparison := weighted_independence_step
  pointwise := pointwise_bound_of_period_estimates
  pointwise_conclusion := period_growth_of_auxiliary_estimates
  coneGeometry := cone_idempotence_input
  idempotenceCondition := base_input2
  weightNormalization := triple_form_bound_step
  independent_condition2 := disc_center_energy_bound
  initialBase := right_base_input
  companionInput2 := finite_energy_disc_bezout
  idempotent := idempotent_family_trivialization
  idempotence_consequence := disc_tangent_frame_step
  pointwiseIndependent := right_regularity_condition
  regular := regularity
  sharedInput := analytic_circle_decomposition
  additional_condition := analytic_positive_matrix_factorization
  secondaryCondition := normalized_disc_energy_estimates
  leftBaseStep := cone_witness_stability
  certificate2 := aux_poly_exists_step
  initial_base_condition := log_quadratic_form_levi_lower_bound
  finalCondition := disc_energy_certificate_step
  chart2 := uniform_analytic_cone_charts
  families := analytic_disc_deformation_step
  secondaryStep := disc_frame_perturbation_step
  separate_condition := circleAverage_disc_energy_upper_bound
  joint_initial_condition := analytic_disc_uniform_bound
  baseSecondaryStep := assemble_log_cone_step
  potentialLowerBound := disc_restriction_step
  smallTransversePerturbation := generic_invariant_perturbation_step
  weightMinorant := softplus_smoothing_step
  leftCompanionStep := left_comparison_condition
  extend := galoisCompatibility_holds
  leftExtensionStep := right_comparison_condition
  auxStep := punctured_cone_derivative_bound
  constantEntireCurveLocalBound := amplified_growth
  secondaryConsequence2 := extension_input
  twoCoordinateStep := analytic_graph_evaluation_step
  companionStep := disc_bound_of_projective_separation
  extensionCompanion := extension_companion
  pointwiseCompanion := compatible_chart_ideals_homogeneous_gen
  smoothInput := model_charts_blowup_step
  smoothModel := model_scheme_resolution_step exists_resolution_datum
  left_extension_condition := leftExtensionCondition_holds
  birational := birational2
  noetherNormalization := exists_dominating_ratio_basis
  secondStep := derivation_frame_consequence
  thirdInput := low_degree_section_valuative
  terminal_input := dominates_iff_bounded_degree_relation
  terminal_consequence := transcendence_basis_step
  periodRepresentationWithDenominator := exists_common_period_representation
  right_terminal_condition := right_terminal_condition2
  common_pointwise_consequence := eval_bound_of_valuative_domination
  penultimateInput := complex_point_approximation
  penultimate_consequence := interpolation_contradiction_step
  leftTerminalStep := terminal_pointwise_step
  pointwiseConsequence := homogeneous_decay_bound_step
  sectionFamily_exists := weighted_bound_descent_step
  finalStep := valuative_forms_of_local_disc_bounds
  valuative_forms_of_constant_curves := open_intersection_valuative_step
  left_conclusion := model_coordinate_comparison_step

theorem valuative_forms_of_constant_curves : ValuativeFormsOfConstantCurves := (conclusions_of_inputs_and_proofs hyperbolicity_proof_steps exists_model_of_proj_variety).1

theorem left_conclusion : ValuativeFormsOfChainSeparation := (conclusions_of_inputs_and_proofs hyperbolicity_proof_steps exists_model_of_proj_variety).2

end ArithmeticCore.Hyperbolic2
