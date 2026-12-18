/- Reading edition
Combines a structured collection of auxiliary estimates with model existence to derive
both the entire curve and disc chain criteria for valuative forms.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.A.AlgebraicImplicationsForValuativeBounds

open ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2

structure HyperbolicityProofSteps : Prop where
  base20 : leviFormCalculus
  secondaryInput : diskGreenFormulas
  pointwiseInput : holomorphicMeanValueAndMontel
  baseConsequence : BaseToBaseConsequence
  convolve : BaseConsequenceToRegularization
  independentInput2 : viscosityMeanValueInequality
  base_with_independent_input : MollifiedLowerBoundStep
  common_consequence : LeviFormBoundsStep
  left_base_condition : LeftBaseConditionStep
  right_base_condition : RightBaseConditionStep
  auxiliaryInput2 : hormanderBasicEstimate
  baseWithAuxiliary : BaseWithAuxiliaryInputStep
  pointwiseConsequence2 : PointwiseInputConsequenceStep
  combined_auxiliary_condition : CombinedAuxiliaryConditionStep
  auxiliary_consequence : AuxiliaryConsequenceStep
  intermediate_condition : WeightedHolomorphicApproximationStep2
  paired_input_condition : PairedInputConditionStep
  gramExistence : InitialConditionOfBase
  combined_intermediate_condition : CombinedIntermediateConditionStep
  additionalInput : disjointBallPackingDensity
  joint_base_consequence : JointBaseConsequenceStep
  comparisonInput : concentratedSectionsSmoothTwist
  exists_local_sheets_of_covering : RootMonodromy
  baseComparison : BaseComparisonStep
  intermediate_comparison : IntermediateComparisonStep
  paired_pointwise_condition : PairedPointwiseConditionStep
  joint_comparison : JointComparisonStep
  pointwise : PointwiseEstimateStep2
  pointwise_conclusion : PointwiseConclusionStep
  coneGeometry : ConeGeometry3
  idempotenceCondition : MetricMatrixExistsOfBaseAndIdempotence
  weightNormalization : FormInputOfBaseAndIdempotence
  independent_condition2 : DiscEnergyMeanValueBound
  initialBase : DiscRescalingEstimatesStep
  companionInput2 : DiscBezoutIdentity
  idempotent : DiscIdempotentTrivialization
  idempotence_consequence : DiscFrameExistenceStep
  pointwiseIndependent : SmallPenaltyMaximizerExistenceStep
  regular : DiscRegularityStep
  sharedInput : AnalyticCircleDecomposition
  additional_condition : PositiveMatrixSpectralFactorization
  secondaryCondition : NormalizedLift
  leftBaseStep : AdmissibleWeightStabilityStep
  certificate2 : CertificateOfIdempotenceAndForms
  initial_base_condition : LogQuadraticLeviLowerBoundStep
  finalCondition : NormalizedDiscFrameEstimatesStep
  chart2 : UniformConeChartStep
  families : ConeChartConsequencesStep
  secondaryStep : WeightedDiscVariationBoundStep
  separate_condition : RescaledEnergyVariationBound
  joint_initial_condition : JointInitialConditionStep
  baseSecondaryStep : NearMaximizerWeightLowerBoundStep
  potentialLowerBound : DiscRestrictionHeightBoundStep
  smallTransversePerturbation : InitialIdempotenceConditionStep
  weightMinorant : AdmissibleWeightMinorantStep
  leftCompanionStep : StrictLocalMinorantStep
  extend : TensorValuationExtension
  leftExtensionStep : ChartEnvelopeViscosityStep
  auxStep : BrodyStep
  constantEntireCurveLocalBound : LocalBoundOfConstantEntireCurvesStep
  secondaryConsequence2 : PolynomialGrowthLowerLengthStep
  twoCoordinateStep : PeriodWeightExistenceStep
  companionStep : DiscChainBoundFromConeGeometry
  extensionCompanion : ModelSchemeExistence
  pointwiseCompanion : CommonDegreeIdealGenerators
  smoothInput : ModelRealizationAfterModificationStep
  smoothModel : SmoothModelExistenceStep
  left_extension_condition : ConeOfSmoothModel
  birational : Birational2
  noetherNormalization : ExistsDominatingTranscendenceBasisRatios
  secondStep : DominatingMinorSystemExistenceStep
  thirdInput : ValuativeFormsOfLowDegreeSection
  terminal_input : DominationIffBoundedMonicRelation
  terminal_consequence : TerminalConsequenceStep
  periodRepresentationWithDenominator : ExistsPeriodRepresentationWithDenominator
  right_terminal_condition : BranchDerivativeCompatibility
  common_pointwise_consequence : PeriodPolynomialComparisonStep
  penultimateInput : PrincipalOpenApproximation
  penultimate_consequence : PenultimateConsequenceStep
  leftTerminalStep : TerminalInput
  pointwiseConsequence : LeftTerminalInput
  sectionFamily_exists : TowerHeightBound
  finalStep : ValuativeFormsOfLocalDiscBoundsStep
  valuative_forms_of_constant_curves : ValuativeFormsOfConstantCurvesStep
  left_conclusion : LeftConclusionOfModelAndBirational

theorem conclusions_of_inputs_and_proofs (s : HyperbolicityProofSteps) (hData12 : ModelExists) :
    ValuativeFormsOfConstantCurves ∧ ValuativeFormsOfChainSeparation := by
  have base20 : leviFormCalculus := s.base20
  have secondaryInput : diskGreenFormulas := s.secondaryInput
  have pointwiseInput : holomorphicMeanValueAndMontel := s.pointwiseInput
  have baseConsequence : viscosityPshEquivalence := s.baseConsequence base20
  have convolve : mollifierRegularizesPsh := s.convolve baseConsequence
  have independentInput2 : viscosityMeanValueInequality := s.independentInput2
  have base_with_independent_input : mollifierPreservesMongeAmpere := s.base_with_independent_input base20 independentInput2
  have common_consequence : mongeAmpereLeviBounds := s.common_consequence base20
  have left_base_condition : ConvexityEstimate := s.left_base_condition base20 secondaryInput convolve
  have right_base_condition : negativePshMassBound := s.right_base_condition base20 secondaryInput convolve
  have auxiliaryInput2 : hormanderBasicEstimate := s.auxiliaryInput2
  have baseWithAuxiliary : weakHormanderBasicEstimate := s.baseWithAuxiliary base20 auxiliaryInput2
  have pointwiseConsequence2 : weylLemmaDbar := s.pointwiseConsequence2 pointwiseInput convolve
  have combined_auxiliary_condition : hormanderTwistedL2Estimate := s.combined_auxiliary_condition base20 baseWithAuxiliary pointwiseConsequence2
  have auxiliary_consequence : hormanderEstimateOnCompact := s.auxiliary_consequence base20 combined_auxiliary_condition
  have intermediate_condition : hormanderEstimateWithPshWeight := s.intermediate_condition base20 pointwiseInput convolve auxiliary_consequence
  have paired_input_condition : holomorphicQuadraticApproximation := s.paired_input_condition base20 secondaryInput
  have gramExistence : GramExistenceAndDeterminantChange := s.gramExistence base20
  have combined_intermediate_condition : peakSectionExistence := s.combined_intermediate_condition base20 pointwiseInput baseConsequence gramExistence intermediate_condition paired_input_condition
  have additionalInput : disjointBallPackingDensity := s.additionalInput
  have joint_base_consequence : concentratedSectionsFromMongeAmpere := s.joint_base_consequence base20 pointwiseInput baseConsequence convolve base_with_independent_input common_consequence
    left_base_condition right_base_condition combined_intermediate_condition additionalInput
  have comparisonInput : concentratedSectionsSmoothTwist := s.comparisonInput
  have exists_local_sheets_of_covering : RootMonodromy := s.exists_local_sheets_of_covering
  have baseComparison : HolomorphicRootNeighborhood := s.baseComparison base20
  have intermediate_comparison : weightedHolomorphicApproximation := s.intermediate_comparison base20 pointwiseInput baseConsequence intermediate_condition exists_local_sheets_of_covering
    baseComparison
  have paired_pointwise_condition : polynomialGrowthRepresentation := s.paired_pointwise_condition pointwiseInput exists_local_sheets_of_covering
  have joint_comparison : independentHolomorphicFamily := s.joint_comparison common_consequence joint_base_consequence comparisonInput exists_local_sheets_of_covering
    intermediate_comparison
  have pointwise : LowerDegreeGradientBound := s.pointwise pointwiseInput exists_local_sheets_of_covering
  have pointwise_conclusion : independentPolynomialFamily := s.pointwise_conclusion joint_comparison pointwise paired_pointwise_condition
  have coneGeometry : ConeGeometry3 := s.coneGeometry
  have idempotenceCondition : MetricMatrixExists := s.idempotenceCondition base20 gramExistence coneGeometry
  have weightNormalization : FormRepresentationInput := s.weightNormalization base20 secondaryInput gramExistence coneGeometry
  have independent_condition2 : DiscEnergyMeanValueBound := s.independent_condition2
  have initialBase : DiscRescalingEstimates := s.initialBase gramExistence weightNormalization
  have companionInput2 : DiscBezoutIdentity := s.companionInput2
  have idempotent : DiscIdempotentTrivialization := s.idempotent
  have idempotence_consequence : RescaledDiscFrameExistence := s.idempotence_consequence coneGeometry companionInput2 idempotent
  have pointwiseIndependent : SmallPenaltyMaximizerExistence := s.pointwiseIndependent pointwiseInput gramExistence coneGeometry weightNormalization independent_condition2 initialBase
    idempotence_consequence
  have regular : Regular2 := s.regular gramExistence independent_condition2 initialBase
  have sharedInput : AnalyticCircleDecomposition := s.sharedInput
  have additional_condition : PositiveMatrixSpectralFactorization := s.additional_condition
  have secondaryCondition : GaussianWitnessBoundaryNormalization := s.secondaryCondition secondaryInput coneGeometry sharedInput
  have leftBaseStep : AdmissibleWeightStability := s.leftBaseStep gramExistence coneGeometry weightNormalization
  have certificate2 : Certificate := s.certificate2 gramExistence coneGeometry weightNormalization
  have initial_base_condition : LogHermitianFormLeviLowerBound := s.initial_base_condition base20 gramExistence
  have finalCondition : NormalizedDiscFrameEstimates := s.finalCondition base20 secondaryInput gramExistence coneGeometry weightNormalization additional_condition certificate2
    initial_base_condition
  have chart2 : AdmissibleCondition2 := s.chart2 coneGeometry
  have families : Consequences2 := s.families coneGeometry chart2
  have secondaryStep : WeightedDiscVariationBound := s.secondaryStep secondaryInput gramExistence coneGeometry weightNormalization
    chart2
  have separate_condition : RescaledEnergyVariationBound := s.separate_condition
  have joint_initial_condition : EnergyVariationCorrection := s.joint_initial_condition base20 secondaryInput gramExistence sharedInput
  have baseSecondaryStep : NearMaximizerWeightLowerBound := s.baseSecondaryStep base20 secondaryInput gramExistence coneGeometry weightNormalization
    secondaryCondition finalCondition families secondaryStep separate_condition joint_initial_condition
  have potentialLowerBound : AdmissiblePotentialLowerBound := s.potentialLowerBound gramExistence initialBase idempotence_consequence pointwiseIndependent regular baseSecondaryStep
  have smallTransversePerturbation : SmallTransversePerturbation := s.smallTransversePerturbation base20 gramExistence coneGeometry
  have weightMinorant : AdmissibleWeightMinorant := s.weightMinorant base20 gramExistence coneGeometry weightNormalization leftBaseStep smallTransversePerturbation
  have leftCompanionStep : StrictMinorantOfLocalApproximation := s.leftCompanionStep base20 gramExistence coneGeometry weightNormalization leftBaseStep weightMinorant
  have extend : TensorValuationExtension := s.extend
  have leftExtensionStep : ChartEnvelopeViscosityCondition := s.leftExtensionStep base20 gramExistence coneGeometry weightNormalization leftBaseStep leftCompanionStep
    extend
  have auxStep : Brody2 := s.auxStep base20 pointwiseInput gramExistence sharedInput
  have constantEntireCurveLocalBound : LocalBoundOfConstantEntireCurves := s.constantEntireCurveLocalBound gramExistence auxStep
  have secondaryConsequence2 : LowerLengthBoundOfPolynomialGrowth := s.secondaryConsequence2 base20 secondaryInput gramExistence coneGeometry
  have twoCoordinateStep : PeriodWeightExistence := s.twoCoordinateStep pointwiseInput gramExistence exists_local_sheets_of_covering idempotenceCondition leftBaseStep
    potentialLowerBound leftExtensionStep
  have companionStep : LocalBoundOfDiscChainSeparation := s.companionStep gramExistence coneGeometry
  have extensionCompanion : ModelSchemeExistence := s.extensionCompanion
  have pointwiseCompanion : CommonDegreeIdealGenerators := s.pointwiseCompanion
  have smoothInput : ModelRealizationAfterModification := s.smoothInput pointwiseCompanion
  have smoothModel : SmoothModelExists := s.smoothModel extensionCompanion smoothInput
  have left_extension_condition : ConeOfSmoothModel := s.left_extension_condition
  have birational : Birational2 := s.birational
  have noetherNormalization : ExistsDominatingTranscendenceBasisRatios := s.noetherNormalization
  have secondStep : DominatingMinorSystemExistence := s.secondStep noetherNormalization
  have thirdInput : ValuativeFormsOfLowDegreeSection := s.thirdInput
  have terminal_input : DominationIffBoundedMonicRelation := s.terminal_input
  have terminal_consequence : SectionExistenceAndDimensionBound := s.terminal_consequence terminal_input
  have periodRepresentationWithDenominator : ExistsPeriodRepresentationWithDenominator := s.periodRepresentationWithDenominator
  have right_terminal_condition : BranchDerivativeCompatibility := s.right_terminal_condition
  have common_pointwise_consequence : EvaluationBoundOfDomination := s.common_pointwise_consequence exists_local_sheets_of_covering
  have penultimateInput : PrincipalOpenApproximation := s.penultimateInput
  have penultimate_consequence : DominationOfLinearCombinationBound := s.penultimate_consequence penultimateInput
  have leftTerminalStep : PeriodFrameAvoidingZeroLocus := s.leftTerminalStep gramExistence exists_local_sheets_of_covering periodRepresentationWithDenominator right_terminal_condition
    common_pointwise_consequence
  have pointwiseConsequence : GenericLowerLengthBoundOfSection := s.pointwiseConsequence common_pointwise_consequence secondaryConsequence2
  have sectionFamily_exists : QuantitativeMatrixDescent := s.sectionFamily_exists penultimate_consequence
  have finalStep : ValuativeFormsOfLocalDiscBounds := s.finalStep secondStep thirdInput
    terminal_consequence leftTerminalStep pointwiseConsequence sectionFamily_exists twoCoordinateStep pointwise_conclusion
  have valuative_forms_of_constant_curves : ValuativeFormsOfConstantCurves := s.valuative_forms_of_constant_curves hData12 smoothModel
    left_extension_condition birational constantEntireCurveLocalBound finalStep
  have left_conclusion : ValuativeFormsOfChainSeparation := s.left_conclusion hData12 smoothModel left_extension_condition
    birational companionStep finalStep
  exact ⟨valuative_forms_of_constant_curves, left_conclusion⟩

end ArithmeticCore.Hyperbolic2
