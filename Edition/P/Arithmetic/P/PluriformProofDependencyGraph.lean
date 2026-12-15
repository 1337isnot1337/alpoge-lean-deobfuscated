/- Reading edition
Records the implication graph between intermediate propositions of the pluriform
regularity argument, bundles imported inputs and proof steps, and derives the final
density, finiteness, height and criterion conclusions from them.
-/

import P.Arithmetic.S.SpecializationAndPlaceInterfaces

open ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.PluriformRegularity

def CentersDivisorialStep : Prop := RegularAffineCharts → HeightOneDivisorial → ModelDivisorHasUniformizerAndConstants → DivisorialOfModelDivisor

def LocalMembershipOfHeightOneTests : Prop := RegularAffineCharts → HeightOneExtension → HeightOneDivisorial → LocalMembershipByValuationTests

def UniformizerReduction : Prop := ModelDivisorHasUniformizerAndConstants → FiniteNonUnitCenters

def ModelDivisorOfResidueIndependence : Prop := RegularAffineCharts → HeightOneDivisorial → ExistsResidueRelationWithUnitDerivative → ModelDivisorCriterion

def ResidueIndependenceStep : Prop := DivisorialOfModelDivisor → GenericResidueIndependence

def SmoothSubfieldModelStep : Prop := SmoothRefinementExists → ModelHasFiniteTrdeg → ExistsClosedPointLocalRingSubset → DivisorialOfModelDivisor → FiniteNonUnitCenters → DivisorialOfNontrivialRestriction → FiniteSetChartRefinement → ModelDivisorCriterion →
    GenericResidueIndependence → RegularIntermediateModelExistence

def LocalDerivationsOfDifferentialSpan : Prop := DifferentialBasisAndEvaluation → LocalDifferentialSpan → ExistsLocalDualDerivations

def JacobianComparisonOfDifferentialFacts : Prop := DifferentialBasisAndEvaluation → WedgeAndJacobianComparison

def RatiosBaseChangeStep : Prop := DifferentialBasisAndEvaluation → independenceBaseChange

def JacobianExpansionStep : Prop := DifferentialBasisAndEvaluation → WedgeAndJacobianComparison → RegularFormJacobianExpansion

def OrderFromTranscendenceStep : Prop := ExistsResidueRelationWithUnitDerivative → Order

def WeightDichotomyStep : Prop := ModelDivisorHasUniformizerAndConstants → CenterWeightDichotomy

def LocalExpansionStep : Prop := ModelDivisorHasUniformizerAndConstants → LocalMembershipByValuationTests → ExistsLocalDualDerivations → PluriFormJacobianExpansion → RegularFormJacobianExpansion → Order → CenterWeightDichotomy →
    LocalWeightedExpansion

def SubfieldBoundedFormsStep : Prop := PluriFormAlgebraicityAndLocalBounds → ModelDivisorHasUniformizerAndConstants → WedgeAndJacobianComparison → RegularityOfScaledLogWedge → SubfieldFormsWeightedBounded

def ComplementFieldStep : Prop := PluriFormAlgebraicityAndLocalBounds → SubfieldModelExists → IntermediateModelForPluriFormData

def EmptySystemBoundedStep : Prop := SmoothRefinementExists → ExistsClosedPointLocalRingSubset → FiniteSetChartRefinement → EmptySystemFormsBounded

def LocalGlobalAgreementStep : Prop := ExistsClosedPointLocalRingSubset → RegularIntermediateModelExistence → LocalWeightedExpansion → WeightedExpansionIsRegular → SubfieldFormsWeightedBounded → IntermediateModelForPluriFormData → LocalGlobalCriteriaAgree

def WeightedCriterionStep : Prop := DifferentialBasisAndEvaluation → PluriFormAlgebraicityAndLocalBounds → RegularIntermediateModelExistence → independenceBaseChange → LocalWeightedExpansion → SubfieldFormsWeightedBounded →
    IntermediateModelForPluriFormData → LocalGlobalCriteriaAgree → WeightedFormCriterion

def BoundedCriterionStep : Prop := SmoothRefinementExists → ExistsLocalParametersAtClosedPoint → ModelHasFiniteTrdeg → independenceBaseChange → SubfieldFormsWeightedBounded → IntermediateModelForPluriFormData →
    EmptySystemFormsBounded → LocalGlobalCriteriaAgree → WeightedFormCriterion → BoundedFormCriterion

def SexticCriterionStep : Prop := DifferentialBasisAndEvaluation → ModelDivisorHasUniformizerAndConstants → SexticTranscendentalCriterion

def PointParametersOfAffineSpecialization : Prop := ExistsLocalParametersAtClosedPoint → AffineRelationSpecialization → ModelPointLocalParameters

def PlaceExtensionStep : Prop := ExistsLocalDualDerivations → RegularLocalPlaceExists → AffineRelationSpecialization → PointExtendsToPlace

def PlacesOverPointsStep : Prop := ModelHasFiniteTrdeg → ModelPointLocalParameters → PointExtendsToPlace → RelationsDefinedOverFinite → PlacesOverDefinedPoints

def ImageFinitenessStep : Prop := PlacesOverDefinedPoints → FiniteDescentOfAdjoinAndAlgebraicity → ImageCoordinatesSpecialize → BoundedFormsImageFinite

def HeightBoundReduction2 : Prop := WeightedFormCriterion → LocalGlobalCriteriaAgree → PlacesOverDefinedPoints → FiniteDescentOfAdjoinAndAlgebraicity → ImageCoordinatesSpecialize → SIntegralImpliesTIntegral →
    ProjectiveHeightBound2

def DenseExampleStep : Prop := WeightedFormCriterion → LocalGlobalCriteriaAgree → DenseWeightedExample

structure Inputs : Prop where
  initialEstimate : SmoothRefinementExists
  height10 : RegularAffineCharts
  parameters : ExistsLocalParametersAtClosedPoint
  generate : LocalDifferentialSpan
  heightEstimate : HeightOneDivisorial
  heightReduction : HeightOneExtension
  heightLeftTail : PluriFormAlgebraicityAndLocalBounds
  differentials : DifferentialBasisAndEvaluation

structure AuxiliaryParameterEstimates : Prop where
  trdeg : ModelHasFiniteTrdeg
  centre : ExistsClosedPointLocalRingSubset
  discrete : ModelDivisorHasUniformizerAndConstants
  valuationBound3 : CentersDivisorialStep
  localBound8 : LocalMembershipOfHeightOneTests
  finiteSupport : UniformizerReduction
  restriction : DivisorialOfNontrivialRestriction
  refine : FiniteSetChartRefinement
  dependent : ExistsResidueRelationWithUnitDerivative
  dependence : ModelDivisorOfResidueIndependence
  restrictionData : ResidueIndependenceStep
  transcendence3 : SmoothSubfieldModelStep
  derivations : LocalDerivationsOfDifferentialSpan
  expand : PluriFormJacobianExpansion
  chain : JacobianComparisonOfDifferentialFacts
  ne_zero_and_algebraic_independent_ratios : RatiosBaseChangeStep
  differentialChain : JacobianExpansionStep
  order : OrderFromTranscendenceStep
  discreteData : WeightDichotomyStep
  orderExpansion : LocalExpansionStep
  localData12 : WeightedExpansionIsRegular
  logForms2 : RegularityOfScaledLogWedge
  logDerivativeControl : SubfieldBoundedFormsStep
  complementData : SubfieldModelExists
  baseField : ComplementFieldStep
  centreRefinement : EmptySystemBoundedStep
  local_global_criteria_agree : LocalGlobalAgreementStep
  weighted_form_criterion : WeightedCriterionStep
  bounded_form_criterion : BoundedCriterionStep
  sextic_transcendental_criterion : SexticCriterionStep
  regularityInput : RegularLocalPlaceExists
  baseCase3 : AffineRelationSpecialization
  simple : PointParametersOfAffineSpecialization
  regularity3 : PlaceExtensionStep
  definition : RelationsDefinedOverFinite
  parameterClosure : PlacesOverPointsStep
  constants : FiniteDescentOfAdjoinAndAlgebraicity
  setup10 : ImageCoordinatesSpecialize
  specializationData : SIntegralImpliesTIntegral
  integrality6 : NonDensityOfConstrainedPoints
  transfer : DensePointsTransfer
  constantFieldData : ImageFinitenessStep
  projective_height_bound2 : HeightBoundReduction2
  dense_weighted_example_exists : DenseExampleStep

theorem empty_system_admissible (h : ExistsLocalParametersAtClosedPoint) {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K]
    {X : ImportedModel L K} {n : ℕ} (hn : HasTrdeg2 L K n) (hX : IsSmoothModel X) :
    IsAdmissibleSystem (WeightedEquationSystem.empty X) n :=
  ⟨hn, hX, fun j => j.elim0, fun b q hq => (h L K X n b q hn hX hq).elim fun z hz =>
    ⟨z, fun j => j.elim0, hz, fun j => j.elim0, fun j => j.elim0⟩⟩

theorem empty_system_integral_points_eq {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra F L] (X : ImportedModel L K) :
    {y : Fin (X.M + 1) → F | IsTIntegralWeightedPoint (WeightedEquationSystem.empty X) ∅ y} =
      {y | IsProjectivePoint X (algebraMap F L ∘ y)} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun j => j.elim0, fun j => j.elim0, fun _ _ j => j.elim0⟩⟩

theorem number_field_top_fg (F : Type) [Field F] [NumberField F] : (⊤ : IntermediateField ℚ F).FG :=
  IntermediateField.fg_of_noetherian ⊤

theorem conclusions_of_inputs_and_proofs (i : Inputs) (s : AuxiliaryParameterEstimates) : NumberFieldDensityObstruction ∧ BoundedFormsImageNonDense ∧ WeightedDensityObstruction ∧ WeightedImageFiniteness ∧
    ProjectiveHeightBound2 ∧ WeightedFormCriterion ∧ BoundedFormCriterion ∧ DenseWeightedExample ∧ SexticTranscendentalCriterion ∧ LocalGlobalCriteriaAgree := by
  have trdeg : ModelHasFiniteTrdeg := s.trdeg
  have centre : ExistsClosedPointLocalRingSubset := s.centre
  have discrete : ModelDivisorHasUniformizerAndConstants := s.discrete
  have valuationBound3 : DivisorialOfModelDivisor := s.valuationBound3 i.height10 i.heightEstimate discrete
  have localBound8 : LocalMembershipByValuationTests := s.localBound8 i.height10 i.heightReduction i.heightEstimate
  have finiteSupport : FiniteNonUnitCenters := s.finiteSupport discrete
  have restriction : DivisorialOfNontrivialRestriction := s.restriction
  have refine : FiniteSetChartRefinement := s.refine
  have dependent : ExistsResidueRelationWithUnitDerivative := s.dependent
  have dependence : ModelDivisorCriterion := s.dependence i.height10 i.heightEstimate dependent
  have restrictionData : GenericResidueIndependence := s.restrictionData valuationBound3
  have transcendence3 : RegularIntermediateModelExistence := s.transcendence3 i.initialEstimate trdeg centre valuationBound3 finiteSupport restriction refine dependence
    restrictionData
  have derivations : ExistsLocalDualDerivations := s.derivations i.differentials i.generate
  have expand : PluriFormJacobianExpansion := s.expand
  have chain : WedgeAndJacobianComparison := s.chain i.differentials
  have ne_zero_and_algebraic_independent_ratios : independenceBaseChange := s.ne_zero_and_algebraic_independent_ratios i.differentials
  have differentialChain : RegularFormJacobianExpansion := s.differentialChain i.differentials chain
  have order : Order := s.order dependent
  have discreteData : CenterWeightDichotomy := s.discreteData discrete
  have orderExpansion : LocalWeightedExpansion := s.orderExpansion discrete localBound8 derivations expand differentialChain order
    discreteData
  have localData12 : WeightedExpansionIsRegular := s.localData12
  have logForms2 : RegularityOfScaledLogWedge := s.logForms2
  have logDerivativeControl : SubfieldFormsWeightedBounded := s.logDerivativeControl i.heightLeftTail discrete chain logForms2
  have complementData : SubfieldModelExists := s.complementData
  have baseField : IntermediateModelForPluriFormData := s.baseField i.heightLeftTail complementData
  have centreRefinement : EmptySystemFormsBounded := s.centreRefinement i.initialEstimate centre refine
  have local_global_criteria_agree : LocalGlobalCriteriaAgree := s.local_global_criteria_agree centre transcendence3 orderExpansion localData12 logDerivativeControl baseField
  have weighted_form_criterion : WeightedFormCriterion := s.weighted_form_criterion i.differentials i.heightLeftTail transcendence3 ne_zero_and_algebraic_independent_ratios orderExpansion
    logDerivativeControl baseField local_global_criteria_agree
  have bounded_form_criterion : BoundedFormCriterion := s.bounded_form_criterion i.initialEstimate i.parameters trdeg ne_zero_and_algebraic_independent_ratios
    logDerivativeControl baseField centreRefinement local_global_criteria_agree weighted_form_criterion
  have sextic_transcendental_criterion : SexticTranscendentalCriterion := s.sextic_transcendental_criterion i.differentials discrete
  have regularityInput : RegularLocalPlaceExists := s.regularityInput
  have baseCase3 : AffineRelationSpecialization := s.baseCase3
  have simple : ModelPointLocalParameters := s.simple i.parameters baseCase3
  have regularity3 : PointExtendsToPlace := s.regularity3 derivations regularityInput baseCase3
  have definition : RelationsDefinedOverFinite := s.definition
  have parameterClosure : PlacesOverDefinedPoints := s.parameterClosure trdeg simple regularity3 definition
  have constants : FiniteDescentOfAdjoinAndAlgebraicity := s.constants
  have setup10 : ImageCoordinatesSpecialize := s.setup10
  have specializationData : SIntegralImpliesTIntegral := s.specializationData
  have integrality6 : NonDensityOfConstrainedPoints := s.integrality6
  have transfer : DensePointsTransfer := s.transfer
  have constantFieldData : BoundedFormsImageFinite := s.constantFieldData parameterClosure constants setup10
  have projective_height_bound2 : ProjectiveHeightBound2 := s.projective_height_bound2 weighted_form_criterion local_global_criteria_agree parameterClosure constants setup10 specializationData
  have dense_weighted_example_exists : DenseWeightedExample := s.dense_weighted_example_exists weighted_form_criterion local_global_criteria_agree
  have maps2 : WeightedImageFiniteness := by
    intro L K _ _ _ _ X Δ n E Y hΔ hE
    obtain ⟨-, p, -, hp, -⟩ := id hE
    obtain ⟨-, h₃⟩ := weighted_form_criterion L K X Δ n hΔ
    obtain ⟨m, τ, f, hf⟩ := (h₃ E p ⟨Y⟩ hp).1 hE
    obtain ⟨G, g, hG, hGenerators8, hfin⟩ :=
      constantFieldData L K X Δ p m E Y τ f hΔ.2.1 hp ((local_global_criteria_agree L K X Δ n p m _ _ hΔ).1 hf)
    refine ⟨G, g, hG, hGenerators8, fun F _ _ _ S => ?_, hfin⟩
    obtain ⟨T, -, hT⟩ := specializationData F S
    exact (hfin F T (number_field_top_fg F)).subset fun Q ⟨hQ, y, hy, hYSpec⟩ => ⟨hQ, y, hT L K X Δ y hy, hYSpec⟩
  have dense : WeightedDensityObstruction := by
    intro L K _ _ _ _ X Δ n hΔ
    constructor
    · intro F _ _ _ S hd E _ hE
      obtain ⟨⟨Y⟩, p, hp0, hp, -⟩ := id hE
      obtain ⟨G, g, hG, hGenerators8, hfin, -⟩ := maps2 L K X Δ n E Y hΔ hE
      exact integrality6 L K X E Y p g G F _ hp0 hp hG hGenerators8 (hfin F S) hd
    · intro F _ _ _ T hF hd E _ hE
      obtain ⟨⟨Y⟩, p, hp0, hp, -⟩ := id hE
      obtain ⟨G, g, hG, hGenerators8, -, hfin⟩ := maps2 L K X Δ n E Y hΔ hE
      exact integrality6 L K X E Y p g G F _ hp0 hp hG hGenerators8 (hfin F T hF) hd
  refine ⟨?_, ?_, dense, maps2, projective_height_bound2, weighted_form_criterion, bounded_form_criterion, dense_weighted_example_exists, sextic_transcendental_criterion, local_global_criteria_agree⟩
  · intro L K _ _ _ _ X F _ _ _ hF hd E hc hE
    obtain ⟨X', hX', -⟩ := i.initialEstimate L K X
    obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
    obtain ⟨F', hF', hd'⟩ := transfer L K X X' F hF hd
    rw [← empty_system_integral_points_eq] at hd'
    exact (dense L K X' _ n (empty_system_admissible i.parameters hn hX')).2 F' ∅ hF' hd' E hc (centreRefinement L K X' E hE)
  · intro L K _ _ _ _ X E Y hX hE
    obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
    obtain ⟨G, g, hG, hGenerators8, -, hfin⟩ :=
      maps2 L K X _ n E Y (empty_system_admissible i.parameters hn hX) (centreRefinement L K X E hE)
    exact ⟨G, g, hG, hGenerators8, fun F _ _ _ hF => empty_system_integral_points_eq (F := F) X ▸ hfin F ∅ hF⟩

end ArithmeticCore.PluriformRegularity
