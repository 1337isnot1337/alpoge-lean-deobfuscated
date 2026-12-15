/- Reading edition
Combines all the intermediate implications of the degree theory and intersection
estimates, together with three imported hypotheses, to conclude the dual valuation
criterion.
-/

import P.Arithmetic.D.DependencyChainOfStatements

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields

set_option linter.unusedVariables false

theorem dual_of_auxiliary_results (hStateEnc : DistinctValuesIndependentStep) (hBaseSupp : WeightedPolynomialValuationStatement) (hTransition3 : PrescribedValuesStep) (hAdapted14 : LogSizeAdditivityStep)
    (hSpanProducts : DominationStep) (baseReduction2 : HeightAdditivityStep) (forwardReduction : DivisionStep) (hLiftStep5 : InterpolatedDimensionReduction) (forwardStepAux : UpperCutStep)
    (jointReductionAux : UpperInductionStep) (hLift2 : LiftStatement2) (hLiftCompat3 : ExchangeStep) (scalarExtensionEquiv : ComplexSubfieldFromCardBound) (stepReduction : BaseChangeStep)
    (hConjugation : ConjugationStep) (hWittAvoiding : ModelIndependenceReduction) (hIndep27 : IndepStep) (hPermInvariance : liftReduction) (hCellBound2 : SpanDimensionTransferStatement) (hCellCover2 : MonomialCountStep)
    (hActiveKeysStep : LowerBoundStep) (hGeneralCase : ValuationOfWeightedSumReduction) (extensionAux : SingleTranscendentalStep) (generalCaseReduction : GenericSumStep) (contextReduction : DegreeHeightStep)
    (hRegularMatrices : GaloisIndexStep) (hLeftInvertible : KernelIndexStep) (hBaseStep10 : MainStatement3) (hCombineStep : ConstantExtensionDegreeReduction) (hEstimateAux18 : CanonicalRatioStep)
    (independenceReduction : IndexWeightRepresentationReduction) (hSimultaneousPoles : IntersectionFunctionExistenceReduction) (hEqCase : IndependentWeightsStep) (hFullness : FullOfAlgebraic) (hStageReps : StageRepresentativesFromValuationLaws)
    (hSeq : TransversalityStep) (hDiffBound5 : FactorialLimitStep) (hDiffMain : BinomialGapStep) (hDiffInput3 : CutEstimateStep) (hBoundStep4 : GrowthStep) (hEnergyTotal : MultilinearStep)
    (hEnergyStep2 : TelescopingStep) (hCompare10 : VolumeGrowthStep) (hStepInput : RatioBoundStep) (hStepTransfer2 : RestrictedHomCompositionFromPlainLimit) (hOriginBound : RestrictedHomCompositionReduction) (treeBound : FewOptimalStep)
    (hMainStep7 : EffectiveDifferenceReduction) (hDualStep : DualStep) :
    NormMeanDegreeAxioms → FunctionFieldInputs → GluingAndGenusBound.AlgebraicValuationExtension → Dual := fun baseData12 ctx2 generalInput =>
  have hEncoding2 : TrivialValuationIndependenceAndAlgebraicity := hStateEnc
  have hBaseSupplement : WeightedPolynomialValuationExists := hBaseSupp
  have hIsAdapted : ValClosureSumRealization := hAdapted14
  have hSpanProductsNonzero : BigValClosureDominates := hSpanProducts
  have hBaseReduction2 : HeightAdditiveMonotone := baseReduction2 baseData12
  have hLiftAux20 : Lift := hLift2
  have hScalarExtension : AlgebraicIndependentCardBound := hLiftCompat3
  have hStepReduction : TranscendenceBasisBaseChange := stepReduction
  have hKeyInput2 : SpanDimensionTransfer := hCellBound2
  have hKeyBound5 : monomialCount := hCellCover2
  have hContextReduction : DegreeEqualsMeanLogHeight := contextReduction baseData12 ctx2
  have hErrorInput : GaloisRelIndexCorrespondence := hRegularMatrices
  have hErrorEstimate6 : RelIndexKernelFormula := hLeftInvertible
  have hRightInv2 : AutomorphismExtensionFixingTranscendental := hBaseStep10
  have hUpperLevels : ExistsMultiplicativelyIndependentValues := hEqCase
  have hMatrixInput5 : FactorialDimLimit := hDiffBound5
  have hDegreeInput6 : BinomialAsymptoticGap := hDiffMain
  have hDiff12 : DifferenceSectionDimensionLowerBound := hDiffInput3
  have hProductInput2 : InterIsMultilinear := hEnergyTotal
  have hComparison33 : VolumeGrowthRate := hCompare10
  have hJointReduction : PrescribedValuesExist := hTransition3 generalInput hBaseSupplement
  have hForwardReduction : LinearRelationPolynomialFactorization := forwardReduction hBaseSupplement
  have hScalarExtensionEquiv : ComplexSubfieldExistenceAndExchange := scalarExtensionEquiv hScalarExtension
  have hConjugationLimitExt : AlgebraicCoefficientsOfModelCoordinate := hConjugation hLiftAux20
  have hLocalLift4 : indexWeightInvariance := hPermInvariance hLiftAux20
  have hActiveKeysBounded : ActiveKeysBounded := hActiveKeysStep hSpanProductsNonzero hKeyInput2 hKeyBound5
  have hImportedGeneralCase2 : ValuationOfIndependentWeightedSum := hGeneralCase generalInput hEncoding2
  have hExtensionAux8 : SingleTranscendentalGenerates := extensionAux hScalarExtension
  have hErrorIndex : ConstantExtensionDegreeFormula := hCombineStep hErrorInput hErrorEstimate6 hRightInv2
  have hFull2 : ResidueAndValueGroupOfIndependentValues := hFullness hEncoding2
  have hStageRepresentatives : ExistsFamilyWithDistinctValuations := hStageReps hEncoding2
  have hMatrixAndDegreeTheory : IntersectionGrowthLowerBound := hBoundStep4 hIsAdapted hMatrixInput5 hDegreeInput6 hDiff12
  have hStep : PairOfIntersection := hEnergyStep2 hProductInput2
  have hComparisonStep2 : PlainLimitMultipleBound := hStepInput hComparison33
  have hForwardStep : InterpolatedDimensionAdditivity := hLiftStep5 hForwardReduction
  have hJointAux4 : UpperInduction := jointReductionAux hJointReduction
  have hBoundary8 : ModelCoordinatesAlgebraicallyIndependent := hWittAvoiding hScalarExtension hStepReduction hConjugationLimitExt
  have hGeneralReduction : GenericSumValueFormula := generalCaseReduction hImportedGeneralCase2 hExtensionAux8
  have hIndexReduction : FinrankFirstMomentFormula := hEstimateAux18 hContextReduction hErrorIndex
  have hHitsLocallyClosed : BigSmoothTransverseSpecializationExists := hSeq hEncoding2 hJointReduction hIsAdapted hUpperLevels hFull2 hStageRepresentatives
  have hRestrictedHomComposition : UniformEffectiveDifferenceCriterion := hStepTransfer2 hComparisonStep2
  have hForwardAux : UpperImpliesCut := forwardStepAux hForwardStep
  have hIndependent9 : Indep := hIndep27 hScalarExtensionEquiv hStepReduction hBoundary8
  have hOriginEstimate : EffectiveMultipleOfPairingInequality := hOriginBound hRestrictedHomComposition
  have hIndepReduction : IndexWeightPositiveMultipleRepresentation := independenceReduction hIndependent9 hGeneralReduction hIndexReduction
  have hDegreeTheory2 : IntersectionFunctionExists := hSimultaneousPoles hForwardAux hJointAux4 hLiftAux20 hIndependent9 hLocalLift4 hActiveKeysBounded hIndepReduction
  have hCombinedEstimate7 : ConePlainLimitRepresentation := treeBound hIsAdapted hSpanProductsNonzero hBaseReduction2 hDegreeTheory2 hHitsLocallyClosed hMatrixAndDegreeTheory hStep
  have hTripleIndex : EffectiveDifferenceOfHeightInequalities := hMainStep7 hEncoding2 hIsAdapted hSpanProductsNonzero hBaseReduction2 hScalarExtensionEquiv hOriginEstimate hCombinedEstimate7
  have hDualAux2 : Dual := hDualStep hEncoding2 hTripleIndex
  hDualAux2

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
