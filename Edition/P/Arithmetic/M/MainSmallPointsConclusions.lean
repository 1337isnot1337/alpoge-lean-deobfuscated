/- Reading edition
Assembles all inputs and proof steps to derive global closedness, power ratio dependence,
frame existence and both independent power criteria, and concludes that dense integral
weighted points exclude any witness.
-/

import P.Arithmetic.L.LocalGeneratorsAndChartEquations
import P.Arithmetic.L.LogWedgeBoundsAndTrivialAtlas
import P.Arithmetic.R.RationalFunctionFieldAffineChart
import P.Arithmetic.M.MainTheoremsAssembly
import P.Arithmetic.C.CoordinateQuotientIntegrability
import P.Arithmetic.C.CoordinateLineDerivativeIntegrals
import P.Arithmetic.C.ComplexJacobianChangeOfVariables
import P.Arithmetic.C.CompatibleChartSectionVanishing
import P.Arithmetic.H.HomogeneousPartitionOfUnity
import P.Arithmetic.I.ImplicitCoordinateParametrization
import P.Arithmetic.D.DualEvaluationOfExteriorForms
import P.Arithmetic.D.DualDerivationFamilyFromSpanning
import P.Arithmetic.W.WedgeEvaluationChangeOfBasis
import P.Arithmetic.W.WedgeDivergenceIdentity
import P.Arithmetic.D.DifferentialFormCoordinateTransport
import P.Arithmetic.F.FieldEmbeddingDerivationChainRule
import P.Arithmetic.C.CountableModelComplexEmbedding
import P.Arithmetic.C.ComplexDifferentialFieldExtension
import P.Arithmetic.U.UniformizerWeightedLogDerivatives
import P.Arithmetic.L.LogFormUniformizerSplitting
import P.Arithmetic.R.ResidueFieldDualDerivations
import P.Arithmetic.R.ResidueReductionOfDerivationDeterminants
import P.Arithmetic.B.BoundedFormsByAdicReduction
import P.Arithmetic.P.PointEvaluationAtChartPlaces
import P.Arithmetic.S.ScalingInvariantPointValues
import P.Arithmetic.C.ComplexPointDensityOnModels
import P.Arithmetic.C.ComplexChartsFromProjectiveEquations
import P.Arithmetic.C.ChartEvaluationDerivatives
import P.Arithmetic.C.ChartTransitionDeterminantValues
import P.Arithmetic.C.ChartDivergenceIdentityProof
import P.Arithmetic.E.EvaluatedCoordinateChangeProof
import P.Arithmetic.P.ProjectiveChartEvaluationAssembly
import P.Arithmetic.G.GlobalLogFormClosednessProof
import P.Arithmetic.R.RootFormBoundedRepresentation
import P.Arithmetic.L.LogPluriformCoefficientAlgebraicity
import P.Arithmetic.R.RootExtensionWedgeVanishing
import P.Arithmetic.I.IndependentWedgeVanishingCriterion
import P.Arithmetic.L.LogPluriformPowerReduction
import P.Arithmetic.V.ValuationFramesFromDerivativeBounds
import P.Arithmetic.L.LogPluriformRegularityCriterion
import P.Arithmetic.A.AdaptedPluriformCentreReduction
import P.Arithmetic.E.EmptySystemPluriformRegularity

open ArithmeticCore.V.SchemeSetting2 ArithmeticCore.PluriformRegularity

namespace ArithmeticCore.imports

theorem inputs : Inputs where
  monomial := model_with_local_differential_generators
  equations := projective_chart_bounds
  differentials := PluriformRegularity.inputs.differentials
  parameters := admissible_parameters_exist
  trdeg := exists_trdeg_of_nonempty_model
  centre := exists_closed_point_local_ring_subset
  discrete := constants_and_uniformizer_of_model_divisor
  localBound8 := divisorial_valuation_criterion2 regular_affine_charts PluriformRegularity.inputs.heightReduction height_one_divisorial
  dependent := exists_poly_with_unit_partial
  baseCase3 := chart_point_relations
  localData12 := weighted_expansion_is_regular
  local_global_criteria_agree := local_global_criteria_agree
  weighted_form_criterion := weighted_form_criterion
  bounded_form_criterion := bounded_form_criterion

theorem log_form_and_wedge_steps : LogFormAndWedgeSteps where
  scaleInput := coordinate_quotient_integrability2
  parts := integration_by_parts_of_integrability
  change := integral_image_complex_jacobian
  refinement2 := compatible_chart_vanishing
  partition := projective_partition_of_unity
  implicit := implicit_coordinate_parametrization
  residueInput3 := wedge_representation_and_extensionality
  dual := dual_of_log_tangent_forms
  differentialData := wedge_evaluation_change_of_basis
  chartInput := wedge_divergence_identity
  transport := wedge_equality_under_field_map
  extend := dual_derivation_chain_rule
  embed := intermediate_field_complex_embedding
  complexifyPolynomial := complex_differential_field_extension
  differentialEstimate := log_wedge_bound_of_differential_data
  split := log_form_uniformizer_decomposition
  residueField := residue_field_dual_derivations
  residue := wedge_derivative_integrality_reduction
  bounded := local_wedge_boundedness_reduction
  placeResidue := local_ring_evaluation_reduction
  scale := infinite_depth_scaling
  dualCoreInput := complex_point_density_and_evaluation
  sharpWitness := chart_exists_of_implicit_coordinates
  scaleBound6 := chart_evaluation_derivative
  transition := chart_transition_of_residue_scaling
  chartCompatibility2 := chart_divergence_identity
  overlap := evaluated_change_of_coordinates
  localAssembly := assemble_chart_evaluation_data
  global_log_form_closedness := global_log_form_closedness_proof
  root := log_pluri_form_root_decomposition
  wedgeInput := algebraic_of_log_pluriform
  wedge := wedge_index_from_index
  decompose := independent_wedge_vanishing_criterion
  log_power_ratio_dependence := log_power_reduction_of_algebraicity
  differentialFormCriterion_holds := log_pluri_form_reduction
  centreInput := log_pluri_form_of_regularity
  divisor_criterion_by_independent_powers := adapted_power_centre_reduction
  smooth_criterion_by_independent_powers := empty_system_regularity_reduction

theorem global_log_form_closedness : globalLogFormClosedness := (conclusions_of_inputs_and_proofs inputs log_form_and_wedge_steps).1

theorem log_power_ratio_dependence : logPowerRatioDependence := (conclusions_of_inputs_and_proofs inputs log_form_and_wedge_steps).2.1

theorem differentialFormCriterion_holds : DifferentialFormCriterion := (conclusions_of_inputs_and_proofs inputs log_form_and_wedge_steps).2.2.1

theorem divisor_criterion_by_independent_powers : divisorCriterionByIndependentPowers := (conclusions_of_inputs_and_proofs inputs log_form_and_wedge_steps).2.2.2.1

theorem smooth_criterion_by_independent_powers : smoothCriterionByIndependentPowers := (conclusions_of_inputs_and_proofs inputs log_form_and_wedge_steps).2.2.2.2

theorem no_witness_of_dense_integral_points (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : ImportedModel L K)
    (Δ : WeightedEquationSystem X) (n : ℕ) (hΔ : IsAdmissibleSystem Δ n) (F : Type) [Field F] [NumberField F] [Algebra F L]
    (S : Finset (NumberField.FinitePlace F)) (h : IsDense X {y | IsSIntegralWeightedPoint Δ S y}) :
    ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : _), hasAdaptedIndependentPowers Δ n m ω f :=
  have := (algebraMap L ℂ).charZero
  (divisor_criterion_by_independent_powers L K X Δ n hΔ).1 ((weighted_density_obstruction L K X Δ n hΔ).1 F S h)

end ArithmeticCore.imports
