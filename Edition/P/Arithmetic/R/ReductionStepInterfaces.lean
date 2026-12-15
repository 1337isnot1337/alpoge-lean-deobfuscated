/- Reading edition
Defines the implication statements linking each intermediate result, bundles the inputs
and proof steps, and derives closedness of log forms in every degree together with the
five main conclusions.
-/

import P.Arithmetic.L.LogFormClosednessAndChartCriteria

open ArithmeticCore.PluriformRegularity

namespace ArithmeticCore.imports

def IntegrationByPartsOfIntegrability : Prop := coordinateQuotientIntegrability → CoordinateQuotientIntegrationByParts

def compatibleChartVanishingStep : Prop := coordinateQuotientIntegrability → CoordinateQuotientIntegrationByParts → ComplexChangeOfVariables → compatibleChartVanishing

def DualOfLogTangentForms : Prop := DifferentialBasisAndEvaluation → Dual

def wedgeChangeOfBasisStep : Prop := WedgeRepresentationAndExtensionality → wedgeEvaluationChangeOfBasis

def logFormIntegralityStep : Prop := wedgeEvaluationChangeOfBasis → logFormEvaluationIntegrality

def residueDualDerivationStep : Prop := ModelDivisorHasUniformizerAndConstants → ExistsResidueRelationWithUnitDerivative → residueFieldDualDerivations

def WedgeDerivativeIntegralityReduction : Prop := ModelDivisorHasUniformizerAndConstants → WedgeRepresentationAndExtensionality → wedgeEvaluationChangeOfBasis → wedgeDivergenceIdentity → LogFormUniformizerDecomposition → residueFieldDualDerivations → WedgeDerivativeIntegralityOfClosedness

def LocalWedgeBoundednessReduction : Prop := modelWithLocalDifferentialGenerators → ModelDivisorHasUniformizerAndConstants → LocalMembershipByValuationTests → Dual → wedgeDivergenceIdentity → logFormEvaluationIntegrality → WedgeDerivativeIntegralityOfClosedness → Bounded2

def LocalRingEvaluationReduction : Prop := AffineRelationSpecialization → PointEvaluationViaLocalRing

def ComplexCoordinateChartReduction : Prop := ProjectiveChartBounds → implicitCoordinateParametrization → PointEvaluationViaLocalRing → complexPointDensityAndEvaluation → ComplexCoordinateChartExistence

def chartDerivativeStep : Prop := PointEvaluationViaLocalRing → chartEvaluationDerivative

def chartDataStep : Prop := PointEvaluationViaLocalRing → InfiniteDepthScaling → chartEvaluationDerivative → ChartTransitionDifferentiability

def chartDivergenceStep : Prop := wedgeDivergenceIdentity → PointEvaluationViaLocalRing → chartEvaluationDerivative → chartDivergenceIdentity

def coordinateChangeStep : Prop := wedgeEvaluationChangeOfBasis → PointEvaluationViaLocalRing → evaluatedChangeOfCoordinates

def localChartVanishingStep : Prop := compatibleChartVanishing → projectivePartitionOfUnity → wedgeEvaluationChangeOfBasis → PointEvaluationViaLocalRing → InfiniteDepthScaling → complexPointDensityAndEvaluation → ComplexCoordinateChartExistence → chartEvaluationDerivative
    → ChartTransitionDifferentiability → chartDivergenceIdentity → evaluatedChangeOfCoordinates → vanishingOfLocalChartBounds

def globalClosednessStep : Prop := ModelHasFiniteTrdeg → WedgeRepresentationAndExtensionality → Dual → WedgeEqualityUnderFieldMap → DualDerivationChainRule → IntermediateFieldComplexEmbedding → ComplexBaseChangeWithTranscendenceBasis → LogFormClosedInAllDegrees → globalLogFormClosedness

def LogPluriFormWedgeVanishingReduction : Prop := ModelHasFiniteTrdeg → WedgeRepresentationAndExtensionality → Dual → WedgeEqualityUnderFieldMap → DualDerivationChainRule → LogPluriFormRootDecomposition → AlgebraicityOfLogPluriFormDegreeZero → globalLogFormClosedness → LogPluriFormWedgeVanishing

def wedgeVanishingCriterionStep : Prop := ModelHasFiniteTrdeg → WedgeRepresentationAndExtensionality → Dual → independentWedgeVanishingCriterion

def logPowerDependenceStep : Prop := WedgeRepresentationAndExtensionality → AlgebraicityOfLogPluriFormDegreeZero → LogPluriFormWedgeVanishing → independentWedgeVanishingCriterion → logPowerRatioDependence

def uniformFrameStep2 : Prop := WedgeRepresentationAndExtensionality → LogPluriFormWedgeVanishing → independentWedgeVanishingCriterion → DifferentialFormCriterion

def divisorCriterionStep : Prop := ExistsClosedPointLocalRingSubset → WeightedExpansionIsRegular → WeightedFormCriterion → DifferentialFormCriterion → logPluriFormOfRegularity → divisorCriterionByIndependentPowers

def smoothCriterionStep : Prop := ExistsLocalParametersAtClosedPoint → ModelHasFiniteTrdeg → ExistsClosedPointLocalRingSubset → LocalGlobalCriteriaAgree → BoundedFormCriterion → DifferentialFormCriterion →
    logPluriFormOfRegularity → smoothCriterionByIndependentPowers

structure Inputs : Prop where
  monomial : modelWithLocalDifferentialGenerators
  equations : ProjectiveChartBounds
  differentials : DifferentialBasisAndEvaluation
  parameters : ExistsLocalParametersAtClosedPoint
  trdeg : ModelHasFiniteTrdeg
  centre : ExistsClosedPointLocalRingSubset
  discrete : ModelDivisorHasUniformizerAndConstants
  localBound8 : LocalMembershipByValuationTests
  dependent : ExistsResidueRelationWithUnitDerivative
  baseCase3 : AffineRelationSpecialization
  localData12 : WeightedExpansionIsRegular
  local_global_criteria_agree : LocalGlobalCriteriaAgree
  weighted_form_criterion : WeightedFormCriterion
  bounded_form_criterion : BoundedFormCriterion

structure AuxiliaryParameterEstimates : Prop where
  scaleInput : coordinateQuotientIntegrability
  parts : IntegrationByPartsOfIntegrability
  change : ComplexChangeOfVariables
  refinement2 : compatibleChartVanishingStep
  partition : projectivePartitionOfUnity
  implicit : implicitCoordinateParametrization
  residueInput3 : WedgeRepresentationAndExtensionality
  dual : DualOfLogTangentForms
  differentialData : wedgeChangeOfBasisStep
  chartInput : wedgeDivergenceIdentity
  transport : WedgeEqualityUnderFieldMap
  extend : DualDerivationChainRule
  embed : IntermediateFieldComplexEmbedding
  complexifyPolynomial : ComplexBaseChangeWithTranscendenceBasis
  differentialEstimate : logFormIntegralityStep
  split : LogFormUniformizerDecomposition
  residueField : residueDualDerivationStep
  residue : WedgeDerivativeIntegralityReduction
  bounded : LocalWedgeBoundednessReduction
  placeResidue : LocalRingEvaluationReduction
  scale : InfiniteDepthScaling
  dualCoreInput : complexPointDensityAndEvaluation
  sharpWitness : ComplexCoordinateChartReduction
  scaleBound6 : chartDerivativeStep
  transition : chartDataStep
  chartCompatibility2 : chartDivergenceStep
  overlap : coordinateChangeStep
  localAssembly : localChartVanishingStep
  global_log_form_closedness : globalClosednessStep
  root : LogPluriFormRootDecomposition
  wedgeInput : AlgebraicityOfLogPluriFormDegreeZero
  wedge : LogPluriFormWedgeVanishingReduction
  decompose : wedgeVanishingCriterionStep
  log_power_ratio_dependence : logPowerDependenceStep
  differentialFormCriterion_holds : uniformFrameStep2
  centreInput : logPluriFormOfRegularity
  divisor_criterion_by_independent_powers : divisorCriterionStep
  smooth_criterion_by_independent_powers : smoothCriterionStep

theorem log_form_closed_in_all_degrees (bounded : Bounded2) (localAssembly : vanishingOfLocalChartBounds) : LogFormClosedInAllDegrees := by
  have step : ∀ p, (∀ p', p = p' + 1 → logFormClosedInDegree p') → logFormClosedInDegree p := fun p ih K _ _ t c y D _ hK hn hω _ =>
    (bounded K p t c y ih hK hn hω).elim fun X hX => localAssembly K X p t c y D hn hX.1 hX.2
  intro p
  induction p with
  | zero => exact step 0 fun _ h => absurd h (by omega)
  | succ p ih => exact step _ fun _ h => Nat.succ_injective h ▸ ih

theorem conclusions_of_inputs_and_proofs (i : Inputs) (s : AuxiliaryParameterEstimates) :
    globalLogFormClosedness ∧ logPowerRatioDependence ∧ DifferentialFormCriterion ∧ divisorCriterionByIndependentPowers ∧ smoothCriterionByIndependentPowers := by
  have scaleInput : coordinateQuotientIntegrability := s.scaleInput
  have parts : CoordinateQuotientIntegrationByParts := s.parts scaleInput
  have change : ComplexChangeOfVariables := s.change
  have refinement2 : compatibleChartVanishing := s.refinement2 scaleInput parts change
  have partition : projectivePartitionOfUnity := s.partition
  have implicit : implicitCoordinateParametrization := s.implicit
  have residueInput3 : WedgeRepresentationAndExtensionality := s.residueInput3
  have dual : Dual := s.dual i.differentials
  have differentialData : wedgeEvaluationChangeOfBasis := s.differentialData residueInput3
  have chartInput : wedgeDivergenceIdentity := s.chartInput
  have transport : WedgeEqualityUnderFieldMap := s.transport
  have extend : DualDerivationChainRule := s.extend
  have embed : IntermediateFieldComplexEmbedding := s.embed
  have complexifyPolynomial : ComplexBaseChangeWithTranscendenceBasis := s.complexifyPolynomial
  have differentialEstimate : logFormEvaluationIntegrality := s.differentialEstimate differentialData
  have split : LogFormUniformizerDecomposition := s.split
  have residueField : residueFieldDualDerivations := s.residueField i.discrete i.dependent
  have residue : WedgeDerivativeIntegralityOfClosedness := s.residue i.discrete residueInput3 differentialData chartInput split residueField
  have bounded : Bounded2 := s.bounded i.monomial i.discrete i.localBound8 dual chartInput differentialEstimate residue
  have placeResidue : PointEvaluationViaLocalRing := s.placeResidue i.baseCase3
  have scale : InfiniteDepthScaling := s.scale
  have dualCoreInput : complexPointDensityAndEvaluation := s.dualCoreInput
  have sharpWitness : ComplexCoordinateChartExistence := s.sharpWitness i.equations implicit placeResidue dualCoreInput
  have scaleBound6 : chartEvaluationDerivative := s.scaleBound6 placeResidue
  have transition : ChartTransitionDifferentiability := s.transition placeResidue scale scaleBound6
  have chartCompatibility2 : chartDivergenceIdentity := s.chartCompatibility2 chartInput placeResidue scaleBound6
  have overlap : evaluatedChangeOfCoordinates := s.overlap differentialData placeResidue
  have localAssembly : vanishingOfLocalChartBounds := s.localAssembly refinement2 partition differentialData placeResidue scale dualCoreInput sharpWitness scaleBound6
    transition chartCompatibility2 overlap
  have closed : LogFormClosedInAllDegrees := log_form_closed_in_all_degrees bounded localAssembly
  have global_log_form_closedness : globalLogFormClosedness := s.global_log_form_closedness i.trdeg residueInput3 dual transport extend embed complexifyPolynomial closed
  have root : LogPluriFormRootDecomposition := s.root
  have wedgeInput : AlgebraicityOfLogPluriFormDegreeZero := s.wedgeInput
  have wedge : LogPluriFormWedgeVanishing := s.wedge i.trdeg residueInput3 dual transport extend root wedgeInput global_log_form_closedness
  have decompose : independentWedgeVanishingCriterion := s.decompose i.trdeg residueInput3 dual
  have log_power_ratio_dependence : logPowerRatioDependence := s.log_power_ratio_dependence residueInput3 wedgeInput wedge decompose
  have differentialFormCriterion_holds : DifferentialFormCriterion := s.differentialFormCriterion_holds residueInput3 wedge decompose
  have centreInput : logPluriFormOfRegularity := s.centreInput
  have divisor_criterion_by_independent_powers : divisorCriterionByIndependentPowers := s.divisor_criterion_by_independent_powers i.centre i.localData12 i.weighted_form_criterion differentialFormCriterion_holds
    centreInput
  have smooth_criterion_by_independent_powers : smoothCriterionByIndependentPowers := s.smooth_criterion_by_independent_powers i.parameters i.trdeg i.centre i.local_global_criteria_agree
    i.bounded_form_criterion differentialFormCriterion_holds centreInput
  exact ⟨global_log_form_closedness, log_power_ratio_dependence, differentialFormCriterion_holds, divisor_criterion_by_independent_powers, smooth_criterion_by_independent_powers⟩

end ArithmeticCore.imports
