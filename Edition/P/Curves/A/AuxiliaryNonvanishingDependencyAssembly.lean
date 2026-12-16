/- Reading edition
Organizes field and valuation prerequisites and combines pole-order formulas, integral
chart properties and residue data into stage representatives, step bounds and auxiliary
nonvanishing modulo primes.
-/

import P.Curves.M.MarkedCurveReductionCriteria

namespace ArithmeticCore.SmoothCurveData
open MilnorWood2

structure ExtendedFieldInputs : Prop extends FieldArithmeticInputs where
  cells : Genus2.LaurentFiltrations.CellDecomposition
  place_properties : Field.PlaceProperties
  closureBound : Field.PoleFunctionExists
  order_nonpos_and_gap_encard_eq : Field.RegularRingFacts
  reduction5 : Field.ReductionPreservesDimension
  expansion : Field.CompatibleExpansionReductionExistence
  residueInput2 : Field.PoleBoundedDimension.RiemannRochGenusRealization

structure CurveArithmeticPrerequisites : Prop extends ExtendedFieldInputs where
  hExtension12 : SeparatingDifferentialBasis
  hNormalize4 : DedekindOverringProperties
  scaled3 : ApproximationConditions
  hGeneratorData2 : IntegralClosureChartProperties
  hLocalData9 : FieldProperties
  independent' : PairChoiceIndependence
  hGeneratorAux2 : RiemannRochGenusRealization
  hExtensionAuxiliary : Reduction2
  generator' : LocalIntegralGenerator
  hIntegralityAux : LocalDifferentialDerivativeCriterion
  hIntegrality : TraceDualityCriterion
  hArithmeticData2 : GenusAndRegularFormsDimension
  hHeightAux18 : AffineDedekindModelSmoothness
  hCompanion4 : MainInputs
  hSecondCompanion2 : FunctionFieldBaseChangeProperties
  hHeightBound33 : GenusPreservedByBaseChange
  hFieldAux14 : CommonExtension
  hDiscriminant2 : ExistsSinglePoleFunction
  hNormAux7 : RiemannRochUpperBound
  hNormBound27 : WeightedPoleSpaceRealization
  hDegreeAux13 : PoleSpaceDegreeBounds
  hDegreeBound18 : RationalPlacesAndLaurentEmbeddings
  hDegreeLe7 : DegreeLe2
  hCoefficients : AlgEquivInvariance
  hEstimates3 : Estimates8
  hAuxiliary5 : ValuationExtensionExists
  hExtrapolationInput : ChartRingProperties
  hExtrapolation : EtaleImageProperties
  hVanishing6 : EtaleCoordinateDerivation
  hNonvanishing6 : DvrCompletionExists
  bounded' : Bounded2
  hNonvanishingBound : ChineseRemainderApprox
  hGenerate : Generate2
  hGenerated11 : GenericFiberChartProperties
  hClosure17 : RelativeHeightBoundsExist
  hFiniteness2 : ModelValuationProperties
  hConclusion8 : ComponentChartReduction
  hBaseInput9 : ComponentGermExistence
  hFiniteAux3 : ComponentGermUniqueness
  hCurveInput4 : LocalPoleEquationProperties
  match' : PoleApproximation
  hCurveMatch : Assembly
  hGenerationAux : SimultaneousPoleApproximation
  hDegreeTheory : LocalFinrankBound
  hCompanionBound : SectionLatticeExistence
  dimension' : ReductionPreservesDimension
  hCurveAux4 : ReducedPoleDivisorExistence
  hDimensionAux2 : ReducedDivisorDegreeAndPoleBounds
  hSpaceEq : ComponentValuationUniqueness
  hDifferentialAux : UnramifiedSimpleExtension
  hModulusInput : AtlasAdjoinRootBaseChange
  hDifferentialInput : ModelAdjoinRootBaseChange
  hDifferentialEstimate : UniqueValuationAboveComponent
  hFiniteEstimate2 : ComponentFunctionField
  derive' : ChartDerivationReduction
  hPairingAux2 : RegularDifferentialReduction
  hPairingInput : GenusLeResidueGenus
  cancelsOnSteps2 : ReductionPreservesGenus
  hFieldInput4 : FinitePlaceValuationMembership
  hSubspaceInput : GoodReductionCriterion2
  hArithmeticAux2 : SmoothClosuresOfGoodReduction
  cocycle2 : orthogonalCore
  sections' : RegularFunctionsAndAffineCenters
  hAtlasInput2 : LocalAffinePresentation
  hAtlasExistenceReduction : ExistsEtaleAtlas
  hChartInput2 : GenericFiberOpenAndFunctionField
  hChartReduction : SmoothModelRelativeDimensionOne
  hKernelInput : CurveValuationProperties
  hScalarAux2 : AlgebraicFunctionsAreConstant
  hSections7 : PointsEquivPlaces
  hKernelAux2 : SubalgebrasOfAffinePairCover
  exists_embedding_extension : ExtensionProperty
  hEquivInput : Birational2
  hMatrixData : IntegralClosureOverlap
  hGlobalMatrixApproximationBound : ExistsPresentation
  hApproximationInput : IntegralClosureModelSeparated
  hGlobalInput4 : ModelPropernessAndSmoothness
  hLocalBound19 : GluedModelGenericFiber
  hGlobalBound : ModelGeometricallyIntegral
  hGroupInput : SmoothCurveOfIntegralClosureModel
  hEquivAux4 : FiniteModelRepresentatives
  words' : CurveFunctionFieldComparison
  hSectionAux3 : LocalExpansionsExist
  hModelInput6 : CurveFromFunctionField
  hComparisonInput5 : GenusComparison
  hLocalModel6 : GoodReductionCharacterization
  hModelAux7 : HeightStatementEquivalence

theorem CurveConstructionSteps.before (s : CurveConstructionSteps) (f : ExtendedFieldInputs) : CurveArithmeticPrerequisites :=
  have e := f.toFieldArithmeticInputs
  have hExtension12 := s.separatingParameters e
  have hNormalize4 := s.dedekindOverrings
  have scaled3 := s.scaledApproximation hNormalize4
  have hGeneratorData2 := s.standardCharts e hExtension12 hNormalize4
  have hLocalData9 := s.localKernelData hGeneratorData2 hNormalize4
  have independent' := s.approximationIndependence hNormalize4 scaled3 hLocalData9
  have hGeneratorAux2 := s.riemannRochGenus e hExtension12 hGeneratorData2 hLocalData9
  have hExtensionAuxiliary := s.standardChartReduction e hExtension12 hGeneratorData2
  have generator' := s.monicGenerator e hExtension12 hGeneratorData2 hNormalize4 scaled3 hLocalData9
  have hIntegralityAux := s.localKernelBounds hExtension12 hLocalData9
  have hIntegrality := s.traceDualBounds e hExtension12 hGeneratorData2 hNormalize4 generator' hIntegralityAux
  have hArithmeticData2 := s.genusFromTraceDual hExtension12 hGeneratorData2 independent' hGeneratorAux2 hExtensionAuxiliary hIntegrality
  have hHeightAux18 := s.smoothCharts hExtension12 hNormalize4 hLocalData9
  have hCompanion4 := s.tensorDomain hExtension12
  have hSecondCompanion2 := s.tensorBaseChange hExtension12 hCompanion4
  have hHeightBound33 := s.genusInvariance e hGeneratorData2 hArithmeticData2 hHeightAux18 hSecondCompanion2
  have hFieldAux14 := s.commonExtension
  have hDiscriminant2 := s.localDimension hGeneratorData2 hNormalize4 scaled3 hLocalData9 hGeneratorAux2
  have hNormAux7 := s.poleSpaceBounds hLocalData9
  have hNormBound27 := s.globalPoleBounds e hExtension12 hGeneratorData2 hLocalData9 hDiscriminant2 hNormAux7
  have hDegreeAux13 := s.poleDegreeBounds e hExtension12 hGeneratorData2
  have hDegreeBound18 := s.rationalPlacesAndExpansions
  have hDegreeLe7 := s.degreeUnderReduction
  have hCoefficients := s.transportByEquivalence
  have hEstimates3 := s.valuationPullback
  have hAuxiliary5 := s.reductionBounds e hArithmeticData2 hSecondCompanion2 hHeightBound33 hDegreeLe7 hEstimates3
  have hExtrapolationInput := s.chartRings
  have hExtrapolation := s.etaleImages
  have hVanishing6 := s.etaleDerivation
  have hNonvanishing6 := s.dvrCompletion
  have bounded' := s.finiteGenerationOverCompleteDvr
  have hNonvanishingBound := s.chineseRemainderApproximation hNonvanishing6 bounded'
  have hGenerate := s.valuationForProperSubalgebra
  have hGenerated11 := s.etaleGenericFiber hExtrapolationInput hExtrapolation
  have hClosure17 := s.etaleKernelMatrix hExtrapolationInput hExtrapolation hEstimates3
  have hFiniteness2 := s.genericComponents hExtrapolationInput hExtrapolation hEstimates3
  have hConclusion8 := s.componentReduction hFiniteness2 hExtrapolation hEstimates3
  have hBaseInput9 := s.componentGerms hNormalize4 hExtrapolationInput hEstimates3 hGenerated11 hFiniteness2 hConclusion8
  have hFiniteAux3 := s.germUniqueness hFiniteness2
  have hCurveInput4 := s.localPoleEquations hGeneratorData2 hLocalData9 hEstimates3 hFiniteness2
  have match' := s.genericFiberApproximation hGeneratorData2 hLocalData9 hNormalize4 scaled3 hGenerated11
  have hCurveMatch := s.localPoleAssembly hGeneratorData2 hNormalize4 hEstimates3 hFiniteAux3 hCurveInput4 match'
  have hGenerationAux := s.simultaneousPoles hExtension12 hGeneratorData2 hNonvanishingBound hGenerate match' hCurveMatch
  have hDegreeTheory := s.poleDegreeTheory hExtension12 hGeneratorData2 hLocalData9 hFiniteness2 hEstimates3 hGenerationAux
  have hCompanionBound := s.scaledPeriods hCompanion4 hExtrapolationInput hNonvanishing6 bounded' hFiniteness2
  have dimension' := s.reductionDimension hFiniteness2 hEstimates3 hCompanionBound
  have hCurveAux4 := s.reducedPoleDivisor hLocalData9 hFiniteness2 hEstimates3 hBaseInput9 hCurveInput4 hDegreeTheory
  have hDimensionAux2 := s.reducedBounds e hExtension12 hNormAux7 hDegreeAux13 hFiniteness2 hCurveInput4 hDegreeTheory dimension'
  have hSpaceEq := s.uniqueValuation hExtension12 hFiniteAux3 hDegreeTheory hCurveAux4 hDimensionAux2
  have hDifferentialAux := s.unramifiedExtension
  have hModulusInput := s.atlasBaseChange
  have hDifferentialInput := s.modelBaseChange hCompanion4 hSecondCompanion2 hDifferentialAux hModulusInput
  have hDifferentialEstimate := s.liftComponentValuation hEstimates3 hDifferentialAux hDifferentialInput hSpaceEq
  have hFiniteEstimate2 := s.componentField hEstimates3 hFiniteness2 hDifferentialEstimate
  have derive' := s.reduceEtaleCharts hNormalize4 hVanishing6 hEstimates3 hGenerated11 hFiniteness2
  have hPairingAux2 := s.reduceDifferentials hBaseInput9 derive'
  have hPairingInput := s.genusBound hExtension12 hArithmeticData2 hGenerated11 dimension' derive' hPairingAux2
  have cancelsOnSteps2 := s.stepCancellation hExtension12 hArithmeticData2 hNormBound27 hDegreeAux13 hDegreeLe7 dimension' hCurveAux4
    hDimensionAux2 hFiniteEstimate2 hPairingInput
  have hFieldInput4 := s.finitePlaceMembership
  have hSubspaceInput := s.residueFiltrations hArithmeticData2 hClosure17 hFiniteness2 cancelsOnSteps2 hFieldInput4
  have hArithmeticAux2 := s.smoothClosures e hGeneratorData2 hArithmeticData2 hHeightAux18
  have cocycle2 := s.uniqueCenter
  have sections' := s.affineCenters
  have hAtlasInput2 := s.localPresentation
  have hAtlasExistenceReduction := s.etaleAtlas cocycle2 sections' hAtlasInput2
  have hChartInput2 := s.genericFiberOpen
  have hChartReduction := s.schemeInputs hChartInput2
  have hKernelInput := s.affineChartValuations hNormalize4 hExtrapolation hExtrapolationInput cocycle2 sections' hAtlasInput2
  have hScalarAux2 := s.algebraicFunctionsConstant
  have hSections7 := s.pointsFromLocalRings hKernelInput
  have hKernelAux2 := s.localCurveData hNormalize4 hLocalData9 sections' hKernelInput
  have exists_embedding_extension := s.tensorExtension hKernelInput
  have hEquivInput := s.birationalCriterion exists_embedding_extension
  have hMatrixData := s.integralClosureOverlap
  have hGlobalMatrixApproximationBound := s.localPresentations hMatrixData
  have hApproximationInput := s.separatedModel
  have hGlobalInput4 := s.modelProperties hMatrixData hApproximationInput
  have hLocalBound19 := s.genericFiber hMatrixData
  have hGlobalBound := s.modelTensorData hCompanion4
  have hGroupInput := s.smoothCurveModel e hExtension12 hGeneratorData2 hHeightAux18 hGlobalInput4 hGlobalBound
  have hEquivAux4 := s.birationalLaurentFrames hEquivInput
  have words' := s.curveFunctionFields hArithmeticData2 hKernelInput hScalarAux2 hSections7
  have hSectionAux3 := s.curvesFromSections hLocalData9 hDegreeBound18 sections' hKernelInput hSections7
  have hModelInput6 := s.heightAndModelReduction hGlobalMatrixApproximationBound hGroupInput
  have hComparisonInput5 := s.genusComparison hArithmeticData2 hKernelAux2 hEquivInput hGlobalMatrixApproximationBound hGroupInput words'
  have hLocalModel6 := s.genusInputs hSubspaceInput hArithmeticAux2 hAtlasExistenceReduction hChartInput2 hChartReduction hEquivInput hGlobalMatrixApproximationBound
    hGlobalInput4 hLocalBound19 hGroupInput words'
  have hModelAux7 := s.curveInputs hArithmeticData2 hCoefficients words' hSectionAux3 hModelInput6 hLocalModel6 hFieldInput4
  ⟨f, hExtension12, hNormalize4, scaled3, hGeneratorData2, hLocalData9, independent', hGeneratorAux2, hExtensionAuxiliary, generator', hIntegralityAux,
    hIntegrality, hArithmeticData2, hHeightAux18, hCompanion4, hSecondCompanion2, hHeightBound33, hFieldAux14, hDiscriminant2, hNormAux7,
    hNormBound27, hDegreeAux13, hDegreeBound18, hDegreeLe7, hCoefficients, hEstimates3, hAuxiliary5, hExtrapolationInput,
    hExtrapolation, hVanishing6, hNonvanishing6, bounded', hNonvanishingBound, hGenerate, hGenerated11, hClosure17, hFiniteness2,
    hConclusion8, hBaseInput9, hFiniteAux3, hCurveInput4, match', hCurveMatch, hGenerationAux, hDegreeTheory, hCompanionBound, dimension',
    hCurveAux4, hDimensionAux2, hSpaceEq, hDifferentialAux, hModulusInput, hDifferentialInput, hDifferentialEstimate,
    hFiniteEstimate2, derive', hPairingAux2, hPairingInput, cancelsOnSteps2, hFieldInput4, hSubspaceInput, hArithmeticAux2, cocycle2,
    sections', hAtlasInput2, hAtlasExistenceReduction, hChartInput2, hChartReduction, hKernelInput, hScalarAux2, hSections7,
    hKernelAux2, exists_embedding_extension, hEquivInput, hMatrixData, hGlobalMatrixApproximationBound, hApproximationInput, hGlobalInput4, hLocalBound19, hGlobalBound,
    hGroupInput, hEquivAux4, words', hSectionAux3, hModelInput6, hComparisonInput5, hLocalModel6, hModelAux7⟩

def PoleOrderFormulaOfPrerequisites : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure
def GenusZeroOfPoleOrderFormula : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → GenusZeroGeneratorCriterion
def LaurentNormalizationOfPoleOrder : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → NormalizedLaurentExpansion
def LocalModelInputOfPrerequisites : Prop := CurveArithmeticPrerequisites → SmoothFiniteParameterClosures
def AuxiliaryChartInput : Prop := CurveArithmeticPrerequisites → ReductionOfParameterClosure
def IntegralChartsOfPoleOrder : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → PoleParameterClosureProperties
def ModelConstructionInput : Prop := CurveArithmeticPrerequisites → DominatedGermExistence
def ModelCompatibilityInput : Prop := CurveArithmeticPrerequisites → MarkedGermUniquenessAndLifting
def ModelConstructionOfCompatibility : Prop := CurveArithmeticPrerequisites → DominatedGermExistence → MarkedGermUniquenessAndLifting → MarkedValuationRefinement
def ModelComparisonOfConstruction : Prop := CurveArithmeticPrerequisites → DominatedGermExistence → MarkedGermUniquenessAndLifting → MarkedValuationRefinement → SimultaneousMarkedApproximation
def ModelComparisonInput : Prop := CurveArithmeticPrerequisites → FiniteUnramifiedOfResidueLifting
def ModelDataOfComparison : Prop := CurveArithmeticPrerequisites → DominatedGermExistence → MarkedValuationRefinement → SimultaneousMarkedApproximation → FiniteUnramifiedOfResidueLifting → MarkedModelUnramifiedQuotient
def NormalizedChartsOfModelData : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → NormalizedLaurentExpansion → ReductionOfParameterClosure → PoleParameterClosureProperties → MarkedModelUnramifiedQuotient → MarkedReductionOfAtlas
def LocalModelsOfIntegralCharts : Prop := CurveArithmeticPrerequisites → NormalizedLaurentExpansion → SmoothFiniteParameterClosures → PoleParameterClosureProperties → DivisorReductionOfMarkedParameter
def PoleDataOfPoleOrderFormula : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → PoleParameterOfSmoothFormDisk
def IntegralPoleDataOfCharts : Prop := CurveArithmeticPrerequisites → PoleParameterClosureProperties → PoleParameterOfSmoothFormDisk → MarkedParameterOfDivisorReduction
def RationalModelInput : Prop := CurveArithmeticPrerequisites → UnramifiedAdjoinRootIffUnitDiscr
def ReductionChain2 : Prop := CurveArithmeticPrerequisites → GenusZeroGeneratorCriterion → NormalizedLaurentExpansion → PoleParameterClosureProperties → GenusZeroParameterClosures
def GenusZeroModelOfRationalReduction : Prop := CurveArithmeticPrerequisites → GenusZeroGeneratorCriterion → UnramifiedAdjoinRootIffUnitDiscr → GenusZeroParameterClosures → GenusZeroPolynomialReductionIff
def StepBoundsOfPrerequisites : Prop := CurveArithmeticPrerequisites → StepBounds
def ResidueDegreesOfPrerequisites : Prop := CurveArithmeticPrerequisites → LocalCharacterization
def NormalizedChartAuxiliaryInput : Prop := CurveArithmeticPrerequisites → ModelFunctionFieldAndLocalRings
def NormalizedChartComparisonInput : Prop := CurveArithmeticPrerequisites → MarkedAtlasOfEtaleSubscheme
def LocalReductionInput : Prop := CurveArithmeticPrerequisites → CurveAsGluedGenericFiber
def LocalReductionCompatibility : Prop := CurveArithmeticPrerequisites → GluedChartPointCriterion
def LocalReductionAuxiliaryInput : Prop := CurveArithmeticPrerequisites → EtaleSubschemeOfChartIdeals
def ResidueComparisonOfNormalizedCharts : Prop := CurveArithmeticPrerequisites → MarkedReductionOfAtlas → LocalCharacterization → ModelFunctionFieldAndLocalRings → MarkedAtlasOfEtaleSubscheme → MarkedReductionOfGoodPair
def LocalReductionOfIntegralCharts : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → SmoothFiniteParameterClosures → PoleParameterClosureProperties → LocalCharacterization → CurveAsGluedGenericFiber → GluedChartPointCriterion →
  EtaleSubschemeOfChartIdeals → GoodPairOfMarkedReduction
def StageDataOfPoleAndResidue : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → LocalCharacterization → DivisorIdealExists
def StageComparisonOfPoleAndResidue : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → LocalCharacterization → RadicalIdealGivesDivisor
def StageRepresentativesOfResidueData : Prop := CurveArithmeticPrerequisites → PoleOrderDegreeAndClosure → LocalCharacterization → PointEquivAlgHom
def StageBoundsOfGenusZeroAndResidues : Prop := CurveArithmeticPrerequisites → GenusZeroGeneratorCriterion → LocalCharacterization → DivisorIdealExists → RadicalIdealGivesDivisor → GenusZeroMonicModels
def AuxiliaryDataOfModelComparisons : Prop := CurveArithmeticPrerequisites → DivisorReductionOfMarkedParameter → MarkedParameterOfDivisorReduction → GenusZeroGeneratorCriterion → GenusZeroPolynomialReductionIff → LocalCharacterization → MarkedReductionOfGoodPair →
  GoodPairOfMarkedReduction → PairGoodReductionCriteria
def NonvanishingOfAuxiliaryData : Prop := CurveArithmeticPrerequisites → NormalizedLaurentExpansion → GoodPairOfMarkedReduction → PairGoodReductionCriteria → GoodReductionCriteria

structure MainHypotheses2 : Prop where
  inputAlpha : PoleOrderFormulaOfPrerequisites
  inputBeta : GenusZeroOfPoleOrderFormula
  inputGamma : LaurentNormalizationOfPoleOrder
  inputDelta : LocalModelInputOfPrerequisites
  inputEpsilon : AuxiliaryChartInput
  inputZeta : IntegralChartsOfPoleOrder
  inputEta : ModelConstructionInput
  inputTheta : ModelCompatibilityInput
  inputIota : ModelConstructionOfCompatibility
  inputKappa : ModelComparisonOfConstruction
  inputLambda : ModelComparisonInput
  inputMu : ModelDataOfComparison
  inputNu : NormalizedChartsOfModelData
  inputXi : LocalModelsOfIntegralCharts
  inputOmicron : PoleDataOfPoleOrderFormula
  inputPi : IntegralPoleDataOfCharts
  inputRho : RationalModelInput
  rationalModelReduction : ReductionChain2
  inputSigma : GenusZeroModelOfRationalReduction
  inputTau : StepBoundsOfPrerequisites
  inputUpsilon : ResidueDegreesOfPrerequisites
  inputPhi : NormalizedChartAuxiliaryInput
  inputChi : NormalizedChartComparisonInput
  inputPsi : LocalReductionInput
  inputOmega : LocalReductionCompatibility
  auxAlpha : LocalReductionAuxiliaryInput
  auxBeta : ResidueComparisonOfNormalizedCharts
  auxGamma : LocalReductionOfIntegralCharts
  auxDelta : StageDataOfPoleAndResidue
  auxEpsilon : StageComparisonOfPoleAndResidue
  auxZeta : StageRepresentativesOfResidueData
  auxEta : StageBoundsOfGenusZeroAndResidues
  auxTheta : AuxiliaryDataOfModelComparisons
  auxIota : NonvanishingOfAuxiliaryData

structure AuxiliaryNonvanishingResults : Prop where
  divisor_ideal_exists : DivisorIdealExists
  divisor_of_radical_ideal : RadicalIdealGivesDivisor
  values : PointEquivAlgHom
  genus_zero_monic_model : GenusZeroMonicModels
  pair_good_reduction_iff : PairGoodReductionCriteria
  curve_good_reduction_iff : GoodReductionCriteria
  mem_prime_iff_exists_local_ring : StepBounds

theorem MainHypotheses2.top (s : MainHypotheses2) (b : CurveArithmeticPrerequisites) : AuxiliaryNonvanishingResults :=
  have hInputAlpha := s.inputAlpha b
  have hInputBeta := s.inputBeta b hInputAlpha
  have hInputGamma := s.inputGamma b hInputAlpha
  have hInputDelta := s.inputDelta b
  have hInputEpsilon := s.inputEpsilon b
  have hInputZeta := s.inputZeta b hInputAlpha
  have hInputEta := s.inputEta b
  have hInputTheta := s.inputTheta b
  have hInputIota := s.inputIota b hInputEta hInputTheta
  have hInputKappa := s.inputKappa b hInputEta hInputTheta hInputIota
  have hInputLambda := s.inputLambda b
  have hInputMu := s.inputMu b hInputEta hInputIota hInputKappa hInputLambda
  have hInputNu := s.inputNu b hInputAlpha hInputGamma hInputEpsilon hInputZeta hInputMu
  have hInputXi := s.inputXi b hInputGamma hInputDelta hInputZeta
  have hInputOmicron := s.inputOmicron b hInputAlpha
  have hInputPi := s.inputPi b hInputZeta hInputOmicron
  have hInputRho := s.inputRho b
  have hRationalModelReduction := s.rationalModelReduction b hInputBeta hInputGamma hInputZeta
  have hInputSigma := s.inputSigma b hInputBeta hInputRho hRationalModelReduction
  have hInputTau := s.inputTau b
  have hInputUpsilon := s.inputUpsilon b
  have hInputPhi := s.inputPhi b
  have hInputChi := s.inputChi b
  have hInputPsi := s.inputPsi b
  have hInputOmega := s.inputOmega b
  have hAuxAlpha := s.auxAlpha b
  have hBeta13 := s.auxBeta b hInputNu hInputUpsilon hInputPhi hInputChi
  have hGamma11 := s.auxGamma b hInputAlpha hInputDelta hInputZeta hInputUpsilon hInputPsi hInputOmega hAuxAlpha
  have hDelta18 := s.auxDelta b hInputAlpha hInputUpsilon
  have hEpsilon := s.auxEpsilon b hInputAlpha hInputUpsilon
  have values' := s.auxZeta b hInputAlpha hInputUpsilon
  have hEta12 := s.auxEta b hInputBeta hInputUpsilon hDelta18 hEpsilon
  have hThetaAux19 := s.auxTheta b hInputXi hInputPi hInputBeta hInputSigma hInputUpsilon hBeta13
    hGamma11
  have hIota5 := s.auxIota b hInputGamma hGamma11 hThetaAux19
  ⟨hDelta18, hEpsilon, values', hEta12, hThetaAux19, hIota5, hInputTau⟩

end ArithmeticCore.SmoothCurveData
