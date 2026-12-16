/- Reading edition
Assembles the Shafarevich inputs and extracts the comparison between a smooth curve and
its function field, including genus and the correspondence of rational points with
valuation rings.
-/

import P.Curves.F.FieldArithmeticInputConstruction
import P.Curves.P.PoleVanishingCongruenceSubalgebra
import P.Curves.E.EtaleAtlasAdjoinRootBaseChange
import P.Curves.A.AffineAtlasExistenceReduction
import P.Curves.I.IntegralClosureChartOverlap
import P.Curves.F.FunctionFieldPullbackBySchemeIsomorphisms
import P.Curves.A.AdicLiftingForBoundedSubmodules
import P.Curves.G.GenusComparisonFromCurveModels
import P.Curves.U.UniqueValuationCentersOnProperSchemes
import P.Curves.G.GenericFiberChartLocalization
import P.Curves.E.EtaleCoordinateReduction
import P.Curves.D.DerivationFromEtaleCoordinate
import P.Curves.E.EtaleChartRingProperties
import P.Curves.E.EnumerationOfCurveFunctionFields
import P.Curves.D.DiscreteValuationRingCompletion
import P.Curves.P.PullbackOfResidueFieldValuations
import P.Curves.C.CompositumOfFieldExtensions
import P.Curves.A.AffineCurveRingsAndValuationCenters
import P.Curves.A.AlgebraicFunctionsAreConstant
import P.Curves.H.HeightAndModelInputReduction
import P.Curves.L.LocalEquationDegreeBound
import P.Curves.R.ResidueFieldDegreeReduction
import P.Curves.D.DerivationFractionFieldExtension
import P.Curves.G.GenusInputsFromGeometricData
import P.Curves.D.DimensionPreservationUnderReduction
import P.Curves.C.ComponentGermResidueIdeals
import P.Curves.S.SmoothCurveEtaleChartConstruction
import P.Curves.E.EtaleCoordinateFunctionFields
import P.Curves.D.DiscreteValuationPowerComparison
import P.Curves.R.RationalValuationsAndCurvePoints
import P.Curves.E.ExtendingFunctionFieldEmbeddings
import P.Curves.F.FunctionFieldBaseChange
import P.Curves.F.FunctionFieldBaseChangeBounds
import P.Curves.V.ValuationSubringExtensionLemmas
import P.Curves.R.ResidueFieldAlgebraicClosure
import P.Curves.S.SpecialFiberPrimesInEtaleCharts
import P.Curves.G.GenusTheoryFromTraceDualBounds
import P.Curves.D.DerivationsPreservingValuationRings
import P.Curves.V.ValuationOnFiniteAlgebraExtensions
import P.Curves.L.LocalPlaneGeneratorExistence
import P.Curves.G.GenericComponentChartLocalization
import P.Curves.C.ComponentGeneratorComparison
import P.Curves.T.TensorDomainsOverPerfectFields
import P.Curves.V.ValuationUnitLocalization
import P.Curves.G.GluingIntegralClosureCharts
import P.Curves.S.SmoothCurvesFromReciprocalCharts
import P.Curves.G.GenericFiberOfGluedCurveModels
import P.Curves.G.GeometricIntegralityOfModels
import P.Curves.V.ValuativeLiftingOnReciprocalCharts
import P.Curves.I.IntegralClosureModelSeparation
import P.Curves.D.DivisorSpaceDimensionEstimates
import P.Curves.A.AffineCoverQuotientInvariance
import P.Curves.P.PlaneModelJacobianCriterion
import P.Curves.R.ResidueConstantsAndStepCancellation
import P.Curves.A.AdicDescentOfResidueSpanningFamilies
import P.Curves.S.SmoothCurveLocalValuationRings
import P.Curves.S.SimultaneousApproximationInCurveRings
import P.Curves.C.CommonValuationForcesGermEquality
import P.Curves.M.MonicAdjoinRootModelBaseChange
import P.Curves.K.KaehlerRankOfSmoothModels
import P.Curves.S.SmoothModelGenericFibre
import P.Curves.S.SmoothnessOfParameterClosures
import P.Curves.M.MonicExtensionValuationLift
import P.Curves.C.ComponentUniquenessByContradiction
import P.Curves.L.LocalDimensionFromIntegralDichotomy
import P.Curves.S.SimultaneousSubalgebraApproximation
import P.Curves.D.DedekindValuationSubrings
import P.Curves.D.DedekindApproximationByValuationRings
import P.Curves.F.FinitePlaceValuationMembership
import P.Curves.L.LaurentExpansionsAndRationalPlaces
import P.Curves.F.FunctionFieldValuationQuotients
import P.Curves.H.HeightStatementEquivalenceProof
import P.Curves.R.ReducedPoleDivisorDegree
import P.Curves.L.LocalAlgebraForEachValuation
import P.Curves.P.PoleBoundedSpaceScaling
import P.Curves.R.RationalPointsFromStalkRetractions
import P.Curves.G.GoodReductionCriterionAssembly
import P.Curves.L.LaurentTracePairingDuality
import P.Curves.P.PoleSpaceDimensionCount
import P.Curves.R.RegularFunctionsAndValuationCentres
import P.Curves.U.UniquenessOfComponentGerms
import P.Curves.S.SeparatingParametersAndDifferentials
import P.Curves.S.SmoothnessOfDedekindCurveAlgebras
import P.Curves.P.PoleBoundsAndIntegralClosureDimensions
import P.Curves.D.DifferentAndIntegralClosure
import P.Curves.F.FunctionFieldCoordinateChange
import P.Curves.U.UnramifiedAdjoinRootDVR
import P.Curves.S.SemiabelianBasicExamples

namespace ArithmeticCore.SmoothCurveData

theorem curve_construction_steps : CurveConstructionSteps where
  separatingParameters := separating_parameter_properties
  dedekindOverrings := dedekind_valuation_dictionary
  scaledApproximation := scaled_approximation_of_dedekind
  standardCharts := closure_and_pole_space_properties
  localKernelData := kernel_local_data_of_standard_charts
  approximationIndependence := affine_cover_quotient_invariant
  riemannRochGenus := riemann_roch_dimension_proof
  standardChartReduction := separable_tangent_bound
  monicGenerator := effective_monic_relation_proof
  localKernelBounds := jacobian_criterion_proof
  traceDualBounds := trace_duality_of_monic_generator
  genusFromTraceDual := genus_theory_of_trace_dual_bounds
  smoothCharts := dedekind_curve_algebra_smoothness
  tensorDomain := separable_differential_holds
  tensorBaseChange := base_change_function_field_proof
  genusInvariance := genus_base_change_of_inputs
  commonExtension := exists_compositum
  singlePoleFunction := exists_function_with_single_pole
  poleSpaceBounds := divisor_dimension_bounds
  globalPoleBounds := pole_order_reduction
  poleDegreeBounds := pole_space_finite_proof
  rationalPlacesAndExpansions := laurent_expansions_and_places
  degreeUnderReduction := reduction_degree_bound_proof
  transportByEquivalence := coordinate_change_transport
  valuationPullback := valuation_pullback_through_residue
  reductionBounds := valuation_extension_of_inputs
  chartRings := chart_ring_properties
  etaleImages := etale_coordinate_proof
  etaleDerivation := etale_coordinate_derivation
  dvrCompletion := dvr_completion_exists
  finiteGenerationOverCompleteDvr := bounded_of_adic_completeness
  chineseRemainderApproximation := chinese_remainder_holds
  valuationForProperSubalgebra := generate_of_uniformizer
  etaleGenericFiber := generic_fiber_chart_properties
  etaleKernelMatrix := special_fiber_prime_of_chart_cover
  genericComponents := generic_component_properties
  componentReduction := chart_reduction_etale
  componentGerms := local_germs_of_unit_localization
  germUniqueness := component_germ_uniqueness
  localPoleEquations := component_germ_main
  genericFiberApproximation := approximation_from_scaled_estimates
  localPoleAssembly := germ_equality_of_common_valuation
  simultaneousPoles := pole_congruence_from_approximation
  poleDegreeTheory := local_equation_degree_bound
  scaledPeriods := scaled_periods_from_chart_inputs
  reductionDimension := reduction_dimension_of_scaled_periods
  reducedPoleDivisor := exists_reduced_pole_divisor
  reducedBounds := reduced_pole_divisor_degree
  uniqueValuation := components_agree_by_contradiction
  unramifiedExtension := unramified_extension_dvr_proof
  atlasBaseChange := atlas_adjoin_root_base_change
  modelBaseChange := model_adjoin_root_base_change
  liftComponentValuation := unique_valuation_above_component
  componentField := component_residue_properties
  reduceEtaleCharts := derivation_integrality_proof
  reduceDifferentials := component_derivation_preserves_forms
  genusBound := genus_bound_of_differential_reduction
  stepCancellation := step_cancellation_of_genus_bound
  finitePlaceMembership := finite_place_valuation_membership
  residueFiltrations := good_reduction_criterion_proof
  smoothClosures := smooth_finite_parameter_closures
  uniqueCenter := exists_unique_center_of_proper
  affineCenters := regular_functions_and_affine_centres
  localPresentation := jacobian_chart_exists
  etaleAtlas := atlas_existence_reduction
  genericFiberOpen := generic_fibre_open_immersion
  schemeInputs := kaehler_rank_of_model
  affineChartValuations := curve_valuation_properties_of_charts
  algebraicFunctionsConstant := algebraic_functions_are_constant
  pointsFromLocalRings := localRing_points
  localCurveData := affine_cover_ring_properties
  tensorExtension := exists_morphism_of_field_embedding
  birationalCriterion := curve_iso_iff_field_iso
  integralClosureOverlap := integral_closure_chart_overlap
  localPresentations := presentation_exists
  separatedModel := integral_closure_model_separated
  modelProperties := model_properness_and_smoothness
  genericFiber := generic_fiber_of_glued_model
  modelTensorData := model_geometrically_integral
  smoothCurveModel := smooth_curve_of_integral_closure
  birationalLaurentFrames := finite_curve_field_enumeration
  curveFunctionFields := curve_function_field
  curvesFromSections := rational_valuation_correspondence
  curveConstruction := curve_from_function_field_of_presentation
  genusComparison := genus_comparison_of_model_inputs
  genusInputs := genus_inputs_of_geometric_data
  curveInputs := height_statement_equivalence_proof

theorem effective_height_results : ExplicitBoundsAndTwoVarietyInputs := curve_construction_steps.top field_arithmetic_inputs

theorem curveFieldComparison : CurveFunctionFieldComparison := effective_height_results.curveFieldComparison

theorem curve_model_input : LocalExpansionsExist := effective_height_results.curve_model_input

theorem genus_input : GoodReductionCharacterization := effective_height_results.genus_input

theorem reduction_input : CurveFromFunctionField := effective_height_results.reduction_input

theorem pushout_input : GenusComparison := effective_height_results.pushout_input

theorem birational_input : Birational2 := effective_height_results.birational

theorem classes_input : GenusAndRegularFormsDimension := effective_height_results.classes_input

end ArithmeticCore.SmoothCurveData
