/- Reading edition
Organizes implications among function field, valuation, reduction and scheme results and
combines them into the inputs for explicit bounds and two-variety arguments.
-/

import P.Curves.I.IntegralClosureModelsAndCurveGeometry

namespace ArithmeticCore.SmoothCurveData
open MilnorWood2

structure FieldArithmeticInputs : Prop where
  closure : Field.IntegralClosureProperties
  slope : Field.PoleBoundedDimension.WittWeightAtLeast
  regular : Field.LocalAlgebraProperties
  surjective_to_field : Field.IntegralClosureReductionSurjective

def SeparatingParametersOfFieldInputs : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis
def ScaledApproximationOfDedekindData : Prop := DedekindOverringProperties → ApproximationConditions
def StandardChartsOfFieldInputs : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → DedekindOverringProperties → IntegralClosureChartProperties
def KernelLocalDataOfStandardCharts : Prop := IntegralClosureChartProperties → DedekindOverringProperties → FieldProperties
def IndependenceOfLocalApproximation : Prop := DedekindOverringProperties → ApproximationConditions → FieldProperties → PairChoiceIndependence
def RiemannRochGenusFromInputs : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → IntegralClosureChartProperties → FieldProperties → RiemannRochGenusRealization
def ReductionOfStandardCharts : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → IntegralClosureChartProperties → Reduction2
def LocalGeneratorImplication : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → IntegralClosureChartProperties → DedekindOverringProperties → ApproximationConditions → FieldProperties → LocalIntegralGenerator
def LocalBoundsOfKernelData : Prop := SeparatingDifferentialBasis → FieldProperties → LocalDifferentialDerivativeCriterion
def TraceDualBoundsOfMonicGenerator : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → IntegralClosureChartProperties → DedekindOverringProperties → LocalIntegralGenerator → LocalDifferentialDerivativeCriterion → TraceDualityCriterion
def GenusTheoryOfTraceDualBounds : Prop := SeparatingDifferentialBasis → IntegralClosureChartProperties → PairChoiceIndependence → RiemannRochGenusRealization → Reduction2 → TraceDualityCriterion → GenusAndRegularFormsDimension
def SmoothChartsOfLocalData : Prop := SeparatingDifferentialBasis → DedekindOverringProperties → FieldProperties → AffineDedekindModelSmoothness
def TensorDomainOfFieldProperties : Prop := SeparatingDifferentialBasis → MainInputs
def BaseChangeOfTensorDomain : Prop := SeparatingDifferentialBasis → MainInputs → FunctionFieldBaseChangeProperties
def GenusInvarianceOfBaseChange : Prop := FieldArithmeticInputs → IntegralClosureChartProperties → GenusAndRegularFormsDimension → AffineDedekindModelSmoothness → FunctionFieldBaseChangeProperties → GenusPreservedByBaseChange
def LocalDimensionOfIntegralDichotomy : Prop := IntegralClosureChartProperties → DedekindOverringProperties → ApproximationConditions → FieldProperties → RiemannRochGenusRealization → ExistsSinglePoleFunction
def PoleSpaceBoundsOfKernelData : Prop := FieldProperties → RiemannRochUpperBound
def GlobalBoundsOfPoleSpaceBounds : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → IntegralClosureChartProperties → FieldProperties → ExistsSinglePoleFunction → RiemannRochUpperBound → WeightedPoleSpaceRealization
def PoleDegreeBoundsOfStandardCharts : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → IntegralClosureChartProperties → PoleSpaceDegreeBounds
def ReductionBoundsOfGenusInvariance : Prop := FieldArithmeticInputs → GenusAndRegularFormsDimension → FunctionFieldBaseChangeProperties → GenusPreservedByBaseChange → DegreeLe2 → Estimates8 →
  ValuationExtensionExists
def ValuationPowerOfCompletionBounds : Prop := DvrCompletionExists → Bounded2 → ChineseRemainderApprox
def GenericFiberOfEtaleCharts : Prop := ChartRingProperties → EtaleImageProperties → GenericFiberChartProperties
def KernelMatrixOfEtaleCharts : Prop := ChartRingProperties → EtaleImageProperties → Estimates8 → RelativeHeightBoundsExist
def ImplicationChain : Prop := ChartRingProperties → EtaleImageProperties → Estimates8 → ModelValuationProperties
def ComponentReductionOfGenericRoots : Prop := ModelValuationProperties → EtaleImageProperties → Estimates8 → ComponentChartReduction
def ComponentGermsOfChartReduction : Prop := DedekindOverringProperties → ChartRingProperties → Estimates8 → GenericFiberChartProperties → ModelValuationProperties → ComponentChartReduction → ComponentGermExistence
def GermUniquenessOfGenericRoots : Prop := ModelValuationProperties → ComponentGermUniqueness
def LocalPoleEquationsOfGenericRoots : Prop := IntegralClosureChartProperties → FieldProperties → Estimates8 → ModelValuationProperties → LocalPoleEquationProperties
def PoleApproximationOfGenericFiber : Prop := IntegralClosureChartProperties → FieldProperties → DedekindOverringProperties → ApproximationConditions → GenericFiberChartProperties → PoleApproximation
def AssemblyOfLocalPoleApproximation : Prop := IntegralClosureChartProperties → DedekindOverringProperties → Estimates8 → ComponentGermUniqueness → LocalPoleEquationProperties → PoleApproximation → Assembly
def SimultaneousPolesOfAssembly : Prop := SeparatingDifferentialBasis → IntegralClosureChartProperties → ChineseRemainderApprox → Generate2 → PoleApproximation → Assembly → SimultaneousPoleApproximation
def DegreeTheoryOfSimultaneousPoles : Prop := SeparatingDifferentialBasis → IntegralClosureChartProperties → FieldProperties → ModelValuationProperties → Estimates8 → SimultaneousPoleApproximation → LocalFinrankBound
def ScaledPeriodsOfCompletionBounds : Prop := MainInputs → ChartRingProperties → DvrCompletionExists → Bounded2 → ModelValuationProperties → SectionLatticeExistence
def ReductionDimensionOfScaledPeriods : Prop := ModelValuationProperties → Estimates8 → SectionLatticeExistence → ReductionPreservesDimension
def ReducedPoleDivisorOfDegreeTheory : Prop := FieldProperties → ModelValuationProperties → Estimates8 → ComponentGermExistence → LocalPoleEquationProperties → LocalFinrankBound → ReducedPoleDivisorExistence
def ReducedBoundsOfDimensionPreservation : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → RiemannRochUpperBound → PoleSpaceDegreeBounds → ModelValuationProperties → LocalPoleEquationProperties → LocalFinrankBound → ReductionPreservesDimension →
  ReducedDivisorDegreeAndPoleBounds
def ValuationUniquenessOfReducedBounds : Prop := SeparatingDifferentialBasis → ComponentGermUniqueness → LocalFinrankBound → ReducedPoleDivisorExistence → ReducedDivisorDegreeAndPoleBounds → ComponentValuationUniqueness
def ModelBaseChangeOfAtlasBaseChange : Prop := MainInputs → FunctionFieldBaseChangeProperties → UnramifiedSimpleExtension → AtlasAdjoinRootBaseChange → ModelAdjoinRootBaseChange
def UniqueLiftOfComponentValuation : Prop := Estimates8 → UnramifiedSimpleExtension → ModelAdjoinRootBaseChange → ComponentValuationUniqueness → UniqueValuationAboveComponent
def ComponentFieldOfUniqueValuation : Prop := Estimates8 → ModelValuationProperties → UniqueValuationAboveComponent → ComponentFunctionField
def ChartReductionOfEtaleDerivations : Prop := DedekindOverringProperties → EtaleCoordinateDerivation → Estimates8 → GenericFiberChartProperties → ModelValuationProperties → ChartDerivationReduction
def DifferentialReductionOfChartReduction : Prop := ComponentGermExistence → ChartDerivationReduction → RegularDifferentialReduction
def GenusBoundOfDifferentialReduction : Prop := SeparatingDifferentialBasis → GenusAndRegularFormsDimension → GenericFiberChartProperties → ReductionPreservesDimension → ChartDerivationReduction → RegularDifferentialReduction → GenusLeResidueGenus
def StepCancellationOfGenusBound : Prop := SeparatingDifferentialBasis → GenusAndRegularFormsDimension → WeightedPoleSpaceRealization → PoleSpaceDegreeBounds → DegreeLe2 → ReductionPreservesDimension → ReducedPoleDivisorExistence →
  ReducedDivisorDegreeAndPoleBounds → ComponentFunctionField → GenusLeResidueGenus → ReductionPreservesGenus
def ResidueFiltrationsOfCancellation : Prop := GenusAndRegularFormsDimension → RelativeHeightBoundsExist → ModelValuationProperties → ReductionPreservesGenus → FinitePlaceValuationMembership → GoodReductionCriterion2
def SmoothClosuresOfChartSmoothness : Prop := FieldArithmeticInputs → IntegralClosureChartProperties → GenusAndRegularFormsDimension → AffineDedekindModelSmoothness → SmoothClosuresOfGoodReduction
def EtaleAtlasImplication : Prop := orthogonalCore → RegularFunctionsAndAffineCenters → LocalAffinePresentation → ExistsEtaleAtlas
def SchemeInputConsequence : Prop := GenericFiberOpenAndFunctionField → SmoothModelRelativeDimensionOne
def CurveValuationsOfAffineCharts : Prop := DedekindOverringProperties → EtaleImageProperties → ChartRingProperties → orthogonalCore → RegularFunctionsAndAffineCenters → LocalAffinePresentation → CurveValuationProperties
def PointsImplication : Prop := CurveValuationProperties → PointsEquivPlaces
def LocalCurveDataOfValuations : Prop := DedekindOverringProperties → FieldProperties → RegularFunctionsAndAffineCenters → CurveValuationProperties → SubalgebrasOfAffinePairCover
def TensorExtensionOfCurveValuations : Prop := CurveValuationProperties → ExtensionProperty
def BirationalOfTensorExtension : Prop := ExtensionProperty → Birational2
def PresentationImplication : Prop := IntegralClosureOverlap → ExistsPresentation
def ModelPropertiesOfAuxiliaryBounds : Prop := IntegralClosureOverlap → IntegralClosureModelSeparated → ModelPropernessAndSmoothness
def GenericFiberOfAuxiliaryBounds : Prop := IntegralClosureOverlap → GluedModelGenericFiber
def ModelTensorDataOfTensorDomain : Prop := MainInputs → ModelGeometricallyIntegral
def ModelAssemblyOfSmoothCharts : Prop := FieldArithmeticInputs → SeparatingDifferentialBasis → IntegralClosureChartProperties → AffineDedekindModelSmoothness → ModelPropernessAndSmoothness → ModelGeometricallyIntegral → SmoothCurveOfIntegralClosureModel
def LaurentFramesOfBirational : Prop := Birational2 → FiniteModelRepresentatives
def CurveFieldPropertiesOfSections : Prop := GenusAndRegularFormsDimension → CurveValuationProperties → AlgebraicFunctionsAreConstant → PointsEquivPlaces → CurveFunctionFieldComparison
def CurveModelsOfIndependentSections : Prop := FieldProperties → RationalPlacesAndLaurentEmbeddings → RegularFunctionsAndAffineCenters → CurveValuationProperties → PointsEquivPlaces → LocalExpansionsExist
def ReductionOfHeightAndModelInputs : Prop := ExistsPresentation → SmoothCurveOfIntegralClosureModel → CurveFromFunctionField
def GenusComparisonOfModelInputs : Prop := GenusAndRegularFormsDimension → SubalgebrasOfAffinePairCover → Birational2 → ExistsPresentation → SmoothCurveOfIntegralClosureModel → CurveFunctionFieldComparison → GenusComparison
def GenusInputsOfGeometricData : Prop := GoodReductionCriterion2 → SmoothClosuresOfGoodReduction → ExistsEtaleAtlas → GenericFiberOpenAndFunctionField → SmoothModelRelativeDimensionOne → Birational2 → ExistsPresentation →
  ModelPropernessAndSmoothness → GluedModelGenericFiber → SmoothCurveOfIntegralClosureModel → CurveFunctionFieldComparison → GoodReductionCharacterization
def FinalCurveInputsOfGenusAndReduction : Prop := GenusAndRegularFormsDimension → AlgEquivInvariance → CurveFunctionFieldComparison → LocalExpansionsExist → CurveFromFunctionField → GoodReductionCharacterization → FinitePlaceValuationMembership →
  HeightStatementEquivalence

structure CurveConstructionSteps : Prop where
  separatingParameters : SeparatingParametersOfFieldInputs
  dedekindOverrings : DedekindOverringProperties
  scaledApproximation : ScaledApproximationOfDedekindData
  standardCharts : StandardChartsOfFieldInputs
  localKernelData : KernelLocalDataOfStandardCharts
  approximationIndependence : IndependenceOfLocalApproximation
  riemannRochGenus : RiemannRochGenusFromInputs
  standardChartReduction : ReductionOfStandardCharts
  monicGenerator : LocalGeneratorImplication
  localKernelBounds : LocalBoundsOfKernelData
  traceDualBounds : TraceDualBoundsOfMonicGenerator
  genusFromTraceDual : GenusTheoryOfTraceDualBounds
  smoothCharts : SmoothChartsOfLocalData
  tensorDomain : TensorDomainOfFieldProperties
  tensorBaseChange : BaseChangeOfTensorDomain
  genusInvariance : GenusInvarianceOfBaseChange
  commonExtension : CommonExtension
  localDimension : LocalDimensionOfIntegralDichotomy
  poleSpaceBounds : PoleSpaceBoundsOfKernelData
  globalPoleBounds : GlobalBoundsOfPoleSpaceBounds
  poleDegreeBounds : PoleDegreeBoundsOfStandardCharts
  rationalPlacesAndExpansions : RationalPlacesAndLaurentEmbeddings
  degreeUnderReduction : DegreeLe2
  transportByEquivalence : AlgEquivInvariance
  valuationPullback : Estimates8
  reductionBounds : ReductionBoundsOfGenusInvariance
  chartRings : ChartRingProperties
  etaleImages : EtaleImageProperties
  etaleDerivation : EtaleCoordinateDerivation
  dvrCompletion : DvrCompletionExists
  finiteGenerationOverCompleteDvr : Bounded2
  chineseRemainderApproximation : ValuationPowerOfCompletionBounds
  valuationForProperSubalgebra : Generate2
  etaleGenericFiber : GenericFiberOfEtaleCharts
  etaleKernelMatrix : KernelMatrixOfEtaleCharts
  genericComponents : ImplicationChain
  componentReduction : ComponentReductionOfGenericRoots
  componentGerms : ComponentGermsOfChartReduction
  germUniqueness : GermUniquenessOfGenericRoots
  localPoleEquations : LocalPoleEquationsOfGenericRoots
  genericFiberApproximation : PoleApproximationOfGenericFiber
  localPoleAssembly : AssemblyOfLocalPoleApproximation
  simultaneousPoles : SimultaneousPolesOfAssembly
  poleDegreeTheory : DegreeTheoryOfSimultaneousPoles
  scaledPeriods : ScaledPeriodsOfCompletionBounds
  reductionDimension : ReductionDimensionOfScaledPeriods
  reducedPoleDivisor : ReducedPoleDivisorOfDegreeTheory
  reducedBounds : ReducedBoundsOfDimensionPreservation
  uniqueValuation : ValuationUniquenessOfReducedBounds
  unramifiedExtension : UnramifiedSimpleExtension
  atlasBaseChange : AtlasAdjoinRootBaseChange
  modelBaseChange : ModelBaseChangeOfAtlasBaseChange
  liftComponentValuation : UniqueLiftOfComponentValuation
  componentField : ComponentFieldOfUniqueValuation
  reduceEtaleCharts : ChartReductionOfEtaleDerivations
  reduceDifferentials : DifferentialReductionOfChartReduction
  genusBound : GenusBoundOfDifferentialReduction
  stepCancellation : StepCancellationOfGenusBound
  finitePlaceMembership : FinitePlaceValuationMembership
  residueFiltrations : ResidueFiltrationsOfCancellation
  smoothClosures : SmoothClosuresOfChartSmoothness
  uniqueCenter : orthogonalCore
  affineCenters : RegularFunctionsAndAffineCenters
  localPresentation : LocalAffinePresentation
  etaleAtlas : EtaleAtlasImplication
  genericFiberOpen : GenericFiberOpenAndFunctionField
  schemeInputs : SchemeInputConsequence
  affineChartValuations : CurveValuationsOfAffineCharts
  algebraicFunctionsConstant : AlgebraicFunctionsAreConstant
  pointsFromLocalRings : PointsImplication
  localCurveData : LocalCurveDataOfValuations
  tensorExtension : TensorExtensionOfCurveValuations
  birationalCriterion : BirationalOfTensorExtension
  integralClosureOverlap : IntegralClosureOverlap
  localPresentations : PresentationImplication
  separatedModel : IntegralClosureModelSeparated
  modelProperties : ModelPropertiesOfAuxiliaryBounds
  genericFiber : GenericFiberOfAuxiliaryBounds
  modelTensorData : ModelTensorDataOfTensorDomain
  smoothCurveModel : ModelAssemblyOfSmoothCharts
  birationalLaurentFrames : LaurentFramesOfBirational
  curveFunctionFields : CurveFieldPropertiesOfSections
  curvesFromSections : CurveModelsOfIndependentSections
  heightAndModelReduction : ReductionOfHeightAndModelInputs
  genusComparison : GenusComparisonOfModelInputs
  genusInputs : GenusInputsOfGeometricData
  curveInputs : FinalCurveInputsOfGenusAndReduction

structure ExplicitBoundsAndTwoVarietyInputs : Prop where
  curveFieldComparison : CurveFunctionFieldComparison
  curve_model_input : LocalExpansionsExist
  genus_input : GoodReductionCharacterization
  reduction_input : CurveFromFunctionField
  pushout_input : GenusComparison
  birational : Birational2
  structureData3 : HeightStatementEquivalence
  classes : FiniteModelRepresentatives
  classes_input : GenusAndRegularFormsDimension
  familyData : FunctionFieldBaseChangeProperties
  lift10 : GenusPreservedByBaseChange
  commonExt : CommonExtension
  descend3 : ValuationExtensionExists
  transport : AlgEquivInvariance
  standard : IntegralClosureChartProperties
  jetLift : Estimates8
  orderValuationSubring : FinitePlaceValuationMembership

theorem CurveConstructionSteps.top (s : CurveConstructionSteps) (e : FieldArithmeticInputs) : ExplicitBoundsAndTwoVarietyInputs :=
  have hExtension12 := s.separatingParameters e
  have hNormalize4 := s.dedekindOverrings
  have homogeneousComponent_eval_eq_zero2 := s.scaledApproximation hNormalize4
  have hGeneratorData2 := s.standardCharts e hExtension12 hNormalize4
  have generatorSpec := s.localKernelData hGeneratorData2 hNormalize4
  have independent' := s.approximationIndependence hNormalize4 homogeneousComponent_eval_eq_zero2 generatorSpec
  have hGeneratorAux2 := s.riemannRochGenus e hExtension12 hGeneratorData2 generatorSpec
  have hExtensionAuxiliary := s.standardChartReduction e hExtension12 hGeneratorData2
  have generator' := s.monicGenerator e hExtension12 hGeneratorData2 hNormalize4 homogeneousComponent_eval_eq_zero2 generatorSpec
  have hIntegralityAux := s.localKernelBounds hExtension12 generatorSpec
  have hIntegrality := s.traceDualBounds e hExtension12 hGeneratorData2 hNormalize4 generator' hIntegralityAux
  have hArithmeticData2 := s.genusFromTraceDual hExtension12 hGeneratorData2 independent' hGeneratorAux2 hExtensionAuxiliary hIntegrality
  have hHeightAux18 := s.smoothCharts hExtension12 hNormalize4 generatorSpec
  have hCompanion4 := s.tensorDomain hExtension12
  have hSecondCompanion2 := s.tensorBaseChange hExtension12 hCompanion4
  have hHeightBound33 := s.genusInvariance e hGeneratorData2 hArithmeticData2 hHeightAux18 hSecondCompanion2
  have hFieldAux14 := s.commonExtension
  have hDiscriminant2 := s.localDimension hGeneratorData2 hNormalize4 homogeneousComponent_eval_eq_zero2 generatorSpec hGeneratorAux2
  have hNormAux7 := s.poleSpaceBounds generatorSpec
  have hNormBound27 := s.globalPoleBounds e hExtension12 hGeneratorData2 generatorSpec hDiscriminant2 hNormAux7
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
  have finitenessStep := s.germUniqueness hFiniteness2
  have hCurveInput4 := s.localPoleEquations hGeneratorData2 generatorSpec hEstimates3 hFiniteness2
  have match' := s.genericFiberApproximation hGeneratorData2 generatorSpec hNormalize4 homogeneousComponent_eval_eq_zero2 hGenerated11
  have hCurveMatch := s.localPoleAssembly hGeneratorData2 hNormalize4 hEstimates3 finitenessStep hCurveInput4 match'
  have hGenerationAux := s.simultaneousPoles hExtension12 hGeneratorData2 hNonvanishingBound hGenerate match' hCurveMatch
  have extensionStep := s.poleDegreeTheory hExtension12 hGeneratorData2 generatorSpec hFiniteness2 hEstimates3 hGenerationAux
  have hCompanionBound := s.scaledPeriods hCompanion4 hExtrapolationInput hNonvanishing6 bounded' hFiniteness2
  have dimension' := s.reductionDimension hFiniteness2 hEstimates3 hCompanionBound
  have hCurveAux4 := s.reducedPoleDivisor generatorSpec hFiniteness2 hEstimates3 hBaseInput9 hCurveInput4 extensionStep
  have hDimensionAux2 := s.reducedBounds e hExtension12 hNormAux7 hDegreeAux13 hFiniteness2 hCurveInput4 extensionStep dimension'
  have hSpaceEq := s.uniqueValuation hExtension12 finitenessStep extensionStep hCurveAux4 hDimensionAux2
  have hDifferentialAux := s.unramifiedExtension
  have hModulusInput := s.atlasBaseChange
  have hDifferentialInput := s.modelBaseChange hCompanion4 hSecondCompanion2 hDifferentialAux hModulusInput
  have hDifferentialEstimate := s.liftComponentValuation hEstimates3 hDifferentialAux hDifferentialInput hSpaceEq
  have hFiniteEstimate2 := s.componentField hEstimates3 hFiniteness2 hDifferentialEstimate
  have derive' := s.reduceEtaleCharts hNormalize4 hVanishing6 hEstimates3 hGenerated11 hFiniteness2
  have hPairingAux2 := s.reduceDifferentials hBaseInput9 derive'
  have hPairingInput := s.genusBound hExtension12 hArithmeticData2 hGenerated11 dimension' derive' hPairingAux2
  have dimensionData := s.stepCancellation hExtension12 hArithmeticData2 hNormBound27 hDegreeAux13 hDegreeLe7 dimension' hCurveAux4
    hDimensionAux2 hFiniteEstimate2 hPairingInput
  have hFieldInput4 := s.finitePlaceMembership
  have hSubspaceInput := s.residueFiltrations hArithmeticData2 hClosure17 hFiniteness2 dimensionData hFieldInput4
  have hArithmeticAux2 := s.smoothClosures e hGeneratorData2 hArithmeticData2 hHeightAux18
  have exists_specialization_subalgebra := s.uniqueCenter
  have sections' := s.affineCenters
  have hAtlasInput2 := s.localPresentation
  have hAtlasExistenceReduction := s.etaleAtlas exists_specialization_subalgebra sections' hAtlasInput2
  have hChartInput2 := s.genericFiberOpen
  have hChartReduction := s.schemeInputs hChartInput2
  have hKernelInput := s.affineChartValuations hNormalize4 hExtrapolation hExtrapolationInput exists_specialization_subalgebra sections' hAtlasInput2
  have hScalarAux2 := s.algebraicFunctionsConstant
  have kernelStep := s.pointsFromLocalRings hKernelInput
  have hKernelAux2 := s.localCurveData hNormalize4 generatorSpec sections' hKernelInput
  have kernelData := s.tensorExtension hKernelInput
  have hEquivInput := s.birationalCriterion kernelData
  have hMatrixData := s.integralClosureOverlap
  have hGlobalMatrixApproximationBound := s.localPresentations hMatrixData
  have hApproximationInput := s.separatedModel
  have hGlobalInput4 := s.modelProperties hMatrixData hApproximationInput
  have hLocalBound19 := s.genericFiber hMatrixData
  have hGlobalBound := s.modelTensorData hCompanion4
  have hGroupInput := s.smoothCurveModel e hExtension12 hGeneratorData2 hHeightAux18 hGlobalInput4 hGlobalBound
  have hEquivAux4 := s.birationalLaurentFrames hEquivInput
  have words' := s.curveFunctionFields hArithmeticData2 hKernelInput hScalarAux2 kernelStep
  have hSectionAux3 := s.curvesFromSections generatorSpec hDegreeBound18 sections' hKernelInput kernelStep
  have hModelInput6 := s.heightAndModelReduction hGlobalMatrixApproximationBound hGroupInput
  have hComparisonInput5 := s.genusComparison hArithmeticData2 hKernelAux2 hEquivInput hGlobalMatrixApproximationBound hGroupInput words'
  have hLocalModel6 := s.genusInputs hSubspaceInput hArithmeticAux2 hAtlasExistenceReduction hChartInput2 hChartReduction hEquivInput hGlobalMatrixApproximationBound
    hGlobalInput4 hLocalBound19 hGroupInput words'
  have hModelAux7 := s.curveInputs hArithmeticData2 hCoefficients words' hSectionAux3 hModelInput6 hLocalModel6 hFieldInput4
  ⟨words', hSectionAux3, hLocalModel6, hModelInput6, hComparisonInput5, hEquivInput, hModelAux7, hEquivAux4, hArithmeticData2,
    hSecondCompanion2, hHeightBound33, hFieldAux14, hAuxiliary5, hCoefficients, hGeneratorData2, hEstimates3, hFieldInput4⟩

end ArithmeticCore.SmoothCurveData
