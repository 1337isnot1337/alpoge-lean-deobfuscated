/- Reading edition
Combines the analytic and algebraic inputs with logarithmic Lang–Vojta finiteness
to derive valuative forms from disc chain separation and prove integral point finiteness.
-/

import P.Hyperbolicity.H.HyperbolicFinitenessAssemblyPart2
import P.Hyperbolicity.H.HyperbolicProofDependencyChain
import P.Hyperbolicity.L.LocallyPrincipalIdealSheafTools
import P.Hyperbolicity.S.SingleBoundaryLogarithmicPluriforms
import P.Hyperbolicity.P.PairFramesAndAnalyticTangentLifts
import P.Hyperbolicity.C.ConeTangentMetricConstruction
import P.Hyperbolicity.T.TripleFormBoundStepPart2
import P.Hyperbolicity.D.DiscRescalingIntegralEstimates
import P.Hyperbolicity.D.DiscValueFrameConstruction
import P.Hyperbolicity.D.DeterminantLociAndDiscLimits
import P.Hyperbolicity.P.PenalizedDiscExtremalExistence
import P.Hyperbolicity.D.DiscEnergyTailAndRegularity
import P.Hyperbolicity.H.HomogeneousFrameRescaling
import P.Hyperbolicity.C.CertificateFromAuxiliaryAndElimination
import P.Hyperbolicity.D.DiscEnergyAndCompanionAssembly
import P.Hyperbolicity.P.PositiveScaleRadiusConstruction
import P.Hyperbolicity.A.AnalyticDiscDeformationEstimatesPart2
import P.Hyperbolicity.D.DiscFramePerturbationStepPart2
import P.Hyperbolicity.L.LogConeHypothesisAssembly
import P.Hyperbolicity.D.DiscRestrictionAndIntegralEstimates
import P.Hyperbolicity.C.ConeWitnessStabilityMargins
import P.Hyperbolicity.S.SoftplusSmoothingOnCones
import P.Hyperbolicity.P.ProjectiveDistanceEnvelopeComparison
import P.Hyperbolicity.L.LeviFormComparisonAtLocalMax
import P.Hyperbolicity.P.ProjectiveNeighborhoodGrowthBounds
import P.Hyperbolicity.P.PolynomialGrowthToDiskLowerBounds
import P.Hyperbolicity.A.AnalyticEvaluationOnPolynomialGraphs
import P.Hyperbolicity.M.ModelTransferAlongSchemeTowersPart2
import P.Hyperbolicity.S.SmoothModelsAndLocalMonomialGenerators
import P.Hyperbolicity.H.HomogeneousChartDenominatorClearing
import P.Hyperbolicity.L.LinearEvaluationAndModelComparison
import P.Hyperbolicity.D.DerivationMinorsAndLogGeneralTypePart2
import P.Hyperbolicity.A.AffineChartNormAndTerminalAssemblyPart2
import P.Hyperbolicity.H.HomogeneousEvaluationAndDecayBoundsPart2
import P.Hyperbolicity.D.DescentOfWeightedPolynomialBoundsPart2
import P.Hyperbolicity.A.AdmissibleRatioInfimumAndCounting
import P.Hyperbolicity.M.ModelCoordinatePolynomialComparison
import P.Hyperbolicity.H.HyperbolicityUnderCoordinateRestriction

namespace ArithmeticCore.Hyperbolic2.Log2

theorem generatedLangVojtaFinitenessProof : importedLangVojtaGenerated := lang_vojta_generated_of_finiteness ImportedLogarithmicSpecialAck.finite_integral_ratio_image

theorem inputs : Inputs := by
  have base20 : Hyperbolic2.leviFormCalculus := Hyperbolic2.hyperbolicity_proof_steps.base20
  have secondaryInput : Hyperbolic2.diskGreenFormulas := Hyperbolic2.hyperbolicity_proof_steps.secondaryInput
  have pointwiseInput : Hyperbolic2.holomorphicMeanValueAndMontel := Hyperbolic2.hyperbolicity_proof_steps.pointwiseInput
  have baseConsequence : Hyperbolic2.viscosityPshEquivalence := Hyperbolic2.hyperbolicity_proof_steps.baseConsequence base20
  have convolve : Hyperbolic2.mollifierRegularizesPsh := Hyperbolic2.hyperbolicity_proof_steps.convolve baseConsequence
  have independentInput2 : Hyperbolic2.viscosityMeanValueInequality := Hyperbolic2.hyperbolicity_proof_steps.independentInput2
  have base_with_independent_input : Hyperbolic2.mollifierPreservesMongeAmpere := Hyperbolic2.hyperbolicity_proof_steps.base_with_independent_input base20 independentInput2
  have common_consequence : Hyperbolic2.mongeAmpereLeviBounds := Hyperbolic2.hyperbolicity_proof_steps.common_consequence base20
  have left_base_condition : Hyperbolic2.ConvexityEstimate := Hyperbolic2.hyperbolicity_proof_steps.left_base_condition base20 secondaryInput convolve
  have right_base_condition : Hyperbolic2.negativePshMassBound := Hyperbolic2.hyperbolicity_proof_steps.right_base_condition base20 secondaryInput convolve
  have auxiliaryInput2 : Hyperbolic2.hormanderBasicEstimate := Hyperbolic2.hyperbolicity_proof_steps.auxiliaryInput2
  have baseWithAuxiliary : Hyperbolic2.weakHormanderBasicEstimate := Hyperbolic2.hyperbolicity_proof_steps.baseWithAuxiliary base20 auxiliaryInput2
  have pointwiseConsequence2 : Hyperbolic2.weylLemmaDbar := Hyperbolic2.hyperbolicity_proof_steps.pointwiseConsequence2 pointwiseInput convolve
  have combined_auxiliary_condition : Hyperbolic2.hormanderTwistedL2Estimate := Hyperbolic2.hyperbolicity_proof_steps.combined_auxiliary_condition base20 baseWithAuxiliary pointwiseConsequence2
  have auxiliary_consequence : Hyperbolic2.hormanderEstimateOnCompact := Hyperbolic2.hyperbolicity_proof_steps.auxiliary_consequence base20 combined_auxiliary_condition
  have intermediate_condition : Hyperbolic2.hormanderEstimateWithPshWeight := Hyperbolic2.hyperbolicity_proof_steps.intermediate_condition base20 pointwiseInput convolve
    auxiliary_consequence
  have paired_input_condition : Hyperbolic2.holomorphicQuadraticApproximation := Hyperbolic2.hyperbolicity_proof_steps.paired_input_condition base20 secondaryInput
  have gramExistence : Hyperbolic2.GramExistenceAndDeterminantChange := Hyperbolic2.hyperbolicity_proof_steps.gramExistence base20
  have combined_intermediate_condition : Hyperbolic2.peakSectionExistence := Hyperbolic2.hyperbolicity_proof_steps.combined_intermediate_condition base20 pointwiseInput baseConsequence gramExistence
    intermediate_condition paired_input_condition
  have additionalInput : Hyperbolic2.disjointBallPackingDensity := Hyperbolic2.hyperbolicity_proof_steps.additionalInput
  have joint_base_consequence : Hyperbolic2.concentratedSectionsFromMongeAmpere := Hyperbolic2.hyperbolicity_proof_steps.joint_base_consequence base20 pointwiseInput baseConsequence
    convolve base_with_independent_input common_consequence left_base_condition right_base_condition combined_intermediate_condition additionalInput
  have comparisonInput : Hyperbolic2.concentratedSectionsSmoothTwist := Hyperbolic2.hyperbolicity_proof_steps.comparisonInput
  have exists_local_sheets_of_covering : Hyperbolic2.RootMonodromy := Hyperbolic2.hyperbolicity_proof_steps.exists_local_sheets_of_covering
  have baseComparison : Hyperbolic2.HolomorphicRootNeighborhood := Hyperbolic2.hyperbolicity_proof_steps.baseComparison base20
  have intermediate_comparison : Hyperbolic2.weightedHolomorphicApproximation := Hyperbolic2.hyperbolicity_proof_steps.intermediate_comparison base20 pointwiseInput
    baseConsequence intermediate_condition exists_local_sheets_of_covering baseComparison
  have paired_pointwise_condition : Hyperbolic2.polynomialGrowthRepresentation := Hyperbolic2.hyperbolicity_proof_steps.paired_pointwise_condition pointwiseInput
    exists_local_sheets_of_covering
  have joint_comparison : Hyperbolic2.independentHolomorphicFamily := Hyperbolic2.hyperbolicity_proof_steps.joint_comparison common_consequence joint_base_consequence
    comparisonInput exists_local_sheets_of_covering intermediate_comparison
  have pointwise : Hyperbolic2.LowerDegreeGradientBound := Hyperbolic2.hyperbolicity_proof_steps.pointwise pointwiseInput exists_local_sheets_of_covering
  have pointwise_conclusion : Hyperbolic2.independentPolynomialFamily := Hyperbolic2.hyperbolicity_proof_steps.pointwise_conclusion joint_comparison pointwise
    paired_pointwise_condition
  have coneGeometry : Hyperbolic2.ConeGeometry3 := Hyperbolic2.hyperbolicity_proof_steps.coneGeometry
  have independent_condition2 : Hyperbolic2.DiscEnergyMeanValueBound := Hyperbolic2.hyperbolicity_proof_steps.independent_condition2
  have companionInput2 : Hyperbolic2.DiscBezoutIdentity := Hyperbolic2.hyperbolicity_proof_steps.companionInput2
  have idempotent : Hyperbolic2.DiscIdempotentTrivialization := Hyperbolic2.hyperbolicity_proof_steps.idempotent
  have idempotence_consequence : Hyperbolic2.RescaledDiscFrameExistence := Hyperbolic2.hyperbolicity_proof_steps.idempotence_consequence coneGeometry companionInput2 idempotent
  have sharedInput : Hyperbolic2.AnalyticCircleDecomposition := Hyperbolic2.hyperbolicity_proof_steps.sharedInput
  have additional_condition : Hyperbolic2.PositiveMatrixSpectralFactorization := Hyperbolic2.hyperbolicity_proof_steps.additional_condition
  have secondaryCondition : Hyperbolic2.GaussianWitnessBoundaryNormalization := Hyperbolic2.hyperbolicity_proof_steps.secondaryCondition secondaryInput coneGeometry sharedInput
  have initial_base_condition : Hyperbolic2.LogHermitianFormLeviLowerBound := Hyperbolic2.hyperbolicity_proof_steps.initial_base_condition base20 gramExistence
  have separate_condition : Hyperbolic2.RescaledEnergyVariationBound := Hyperbolic2.hyperbolicity_proof_steps.separate_condition
  have joint_initial_condition : Hyperbolic2.EnergyVariationCorrection := Hyperbolic2.hyperbolicity_proof_steps.joint_initial_condition base20 secondaryInput gramExistence
    sharedInput
  have smallTransversePerturbation : Hyperbolic2.SmallTransversePerturbation := Hyperbolic2.hyperbolicity_proof_steps.smallTransversePerturbation base20 gramExistence coneGeometry
  have extend : Hyperbolic2.TensorValuationExtension := Hyperbolic2.hyperbolicity_proof_steps.extend
  have extensionCompanion : Hyperbolic2.ModelSchemeExistence := Hyperbolic2.hyperbolicity_proof_steps.extensionCompanion
  have pointwiseCompanion : Hyperbolic2.CommonDegreeIdealGenerators := Hyperbolic2.hyperbolicity_proof_steps.pointwiseCompanion
  have left_extension_condition : Hyperbolic2.ConeOfSmoothModel := Hyperbolic2.hyperbolicity_proof_steps.left_extension_condition
  have noetherNormalization : Hyperbolic2.ExistsDominatingTranscendenceBasisRatios := Hyperbolic2.hyperbolicity_proof_steps.noetherNormalization
  have terminal_input : Hyperbolic2.DominationIffBoundedMonicRelation := Hyperbolic2.hyperbolicity_proof_steps.terminal_input
  have terminal_consequence : Hyperbolic2.SectionExistenceAndDimensionBound := Hyperbolic2.hyperbolicity_proof_steps.terminal_consequence terminal_input
  have periodRepresentationWithDenominator : Hyperbolic2.ExistsPeriodRepresentationWithDenominator := Hyperbolic2.hyperbolicity_proof_steps.periodRepresentationWithDenominator
  have right_terminal_condition : Hyperbolic2.BranchDerivativeCompatibility := Hyperbolic2.hyperbolicity_proof_steps.right_terminal_condition
  have common_pointwise_consequence : Hyperbolic2.EvaluationBoundOfDomination := Hyperbolic2.hyperbolicity_proof_steps.common_pointwise_consequence exists_local_sheets_of_covering
  have penultimateInput : Hyperbolic2.PrincipalOpenApproximation := Hyperbolic2.hyperbolicity_proof_steps.penultimateInput
  have penultimate_consequence : Hyperbolic2.DominationOfLinearCombinationBound := Hyperbolic2.hyperbolicity_proof_steps.penultimate_consequence penultimateInput
  exact ⟨gramExistence, coneGeometry, base20, secondaryInput, companionInput2, idempotent, pointwiseInput, independent_condition2, additional_condition,
    initial_base_condition, secondaryCondition, separate_condition, joint_initial_condition, idempotence_consequence, smallTransversePerturbation, extend, exists_local_sheets_of_covering, pointwiseCompanion,
    resolution_exists, principalization, extensionCompanion, left_extension_condition, noetherNormalization, periodRepresentationWithDenominator, right_terminal_condition,
    common_pointwise_consequence, penultimate_consequence, terminal_consequence, pointwise_conclusion, generatedLangVojtaFinitenessProof, infinite_projective_set_variety⟩

theorem log_proof_steps : LogProofSteps where
  initialIdempotence := initial_input
  idempotenceCondition := base_input2
  weightNormalization := triple_form_bound_step
  initialBase := right_base_input
  idempotentStep := disc_value_frame_step
  disc_limit_locus := disc_limit_locus_dichotomy
  pointwiseIndependent := right_regularity_condition
  regular := regularity
  rescale := rescale3
  certificate2 := aux_poly_exists_step
  discFrameWeightBounds := disc_energy_companion_step
  flow := radius_step_of_positive_scale
  families := analytic_disc_deformation_step
  secondaryStep := disc_frame_perturbation_step
  baseSecondaryStep := assemble_log_cone_step
  potentialLowerBound := disc_restriction_step
  leftBaseStep := cone_witness_stability
  weightMinorant := softplus_smoothing_step
  leftCompanionStep := left_comparison_condition
  leftExtensionStep := right_comparison_condition
  constantEntireCurveLocalBound := local_derivative_bound_of_constant_entire_curves
  secondaryConsequence2 := extension_input
  twoCoordinateStep := analytic_graph_evaluation_step
  monomialInput := exists_model_at_tower_top
  smoothModelMonomial := smooth_model_monomial_step
  linearEvalInput := common_chart_generators
  homogeneousRepresentation := eventual_homogeneous_representation
  linearEvalModelComparison := linear_eval_model_comparison_step
  logGeneralTypeWitness := log_general_type_witness_step
  leftTerminalStep := terminal_pointwise_step
  pointwiseConsequence := homogeneous_decay_bound_step
  sectionFamily_exists := weighted_bound_descent_step
  ratio_infimum := ratio_infimum_counting_step
  left_conclusion := model_coordinate_comparison_step
  right_conclusion := coordinate_restriction_finiteness

theorem left_conclusion : ValuativeFormsOfChainSeparation := (conclusions_of_inputs_and_proofs inputs log_proof_steps).1

theorem right_conclusion : IntegralPointFiniteness := (conclusions_of_inputs_and_proofs inputs log_proof_steps).2

end ArithmeticCore.Hyperbolic2.Log2
