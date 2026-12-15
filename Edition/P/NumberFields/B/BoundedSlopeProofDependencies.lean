/- Reading edition
Packages implications connecting lift properties, representation estimates, layered
contractions and frame reductions into a collection of proof obligations.
-/

import P.NumberFields.A.ArithmeticModelStatementsPart2
import P.NumberFields.P.PresentationAndTaylorLiftingImplications
import P.NumberFields.A.AuxiliaryParametersForFrameReductionPart2

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

def representationTransferReduction : Prop := ForMostGoodPrimesLawsHold → WeightedBoundEstimates → ModelPointGeometry → FrameApproximationLawsHold → WittRepresentationTransfer
def representationConsequence : Prop := ForMostGoodPrimesLawsHold → ModelPointGeometry → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → WittRepresentationTransfer → BasicLiftProperties
def ScaleAssemblyReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → CoordinateShiftProfileEstimates → localApproxSumStatement → WittRepresentationTransfer → ScaleAssembly
def CenteredLiftEstimateReduction : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → ModelPointGeometry → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → GenericFiberReductionEstimate → midpointContractionStatement → WittRepresentationTransfer →
  AdjacentLevelShearLift
def witnessReduction : Prop := ForMostGoodPrimesLawsHold → WeightedBoundEstimates → ModelPointGeometry → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → RepresentationDistanceTransfer → WittRepresentationTransfer → LiftDistance
def heightReductionStatement : Prop := ForMostGoodPrimesLawsHold → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → ScaledSumProfileEstimates → WittRepresentationTransfer → LiftOfScaledSumLift
def monomialBasisReduction : Prop := ConstantTaylorJetClosure → DifferentPowerGivesConstantJet → divisibleTraceDualFrameExistence → LatticeBasisAndCoordinateBounds → monomialBasisExists
def weightVectorGramStatement : Prop := LevelWeightNormAndMassLaws
def weightVectorGramConsequence : Prop := LevelWeightNormAndMassLaws → OrderRespectingMatrixInvariance
def swapAtStep : Prop := ModelPointGeometry → LevelWeightNormAndMassLaws → UnitScaleAndSwapInvariance
def frameGramOrderStep : Prop := ModelPointGeometry → LevelWeightNormAndMassLaws → ShearedFiltrationGeometryHolds
def shearDisplacementLiftStep : Prop := CoordinateShiftProfileEstimates → BoundedBlockShear
def liftCombineStep : Prop := ForMostGoodPrimesLawsHold → RowShearEstimates → LevelWeightNormAndMassLaws → ShiftedInterpolationLift
def transferBoundStep : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → WeightedPairingAndNormEstimates → WeightedBoundEstimates → UnitScaleAndSwapInvariance →
  ShiftedInterpolationLift →
  TransferBound
def baseInputStatement : Prop := AveragedHeightBound
def longChainStep : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → ModelPointGeometry → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → WeightedPairingAndNormEstimates → WeightedBoundEstimates →
  midpointContractionStatement → WittRepresentationTransfer → LevelWeightNormAndMassLaws → ShearedFiltrationGeometryHolds → ShiftedInterpolationLift → TransferBound → AveragedHeightBound →
  CutParameterBounds
def shearChainStep : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → WeightedPairingAndNormEstimates → WeightedBoundEstimates → WittRepresentationTransfer →
  LevelWeightNormAndMassLaws → UnitScaleAndSwapInvariance → ShiftedInterpolationLift → TransferBound → AveragedHeightBound →
  LiftParameterBounds
def liftOrderStep : Prop := ForMostGoodPrimesLawsHold → FrameApproximationLawsHold → CoordinateShiftProfileEstimates → WittRepresentationTransfer → BasicLiftProperties → ScaleAssembly → LevelWeightNormAndMassLaws → OrderRespectingMatrixInvariance →
  BasicOrderLiftProperties
def liftCombinationStep : Prop := LogNormAndHouseBounds → BasicLiftProperties → LiftDistance → LevelWeightNormAndMassLaws → BoundedBlockShear → LiftParameterBounds → BasicOrderLiftProperties → DecrementOrderLift
def liftDoublingStep : Prop := BasicLiftProperties → ScaleAssembly → AdjacentLevelShearLift → LiftDistance → LiftOfScaledSumLift → SingleCoordHalvingStep
def liftIterationStep : Prop := BasicLiftProperties → SingleCoordHalvingStep → IteratedSingleCoordLift
def orderedLiftStep : Prop := BasicLiftProperties → LevelWeightNormAndMassLaws → BoundedBlockShear → CutParameterBounds → BasicOrderLiftProperties → SubsetMonomialOrderLift
def liftMergeStep : Prop := SubsetMonomialOrderLift → DecrementOrderLift → BasicOrderLiftProperties → FlagPrimeSelection
def consequenceOfDecrementAndBasicLifts : Prop := DecrementOrderLift → BasicOrderLiftProperties → FlagRowEliminationLift
def chainPrimeSelectionReduction : Prop := ConstantTaylorJetClosure → LogNormAndHouseBounds → LevelWeightNormAndMassLaws → BoundedBlockShear → LiftParameterBounds → DecrementOrderLift → FlagPrimeSelection → FlagRowEliminationLift →
  BasicOrderLiftProperties → PrimeSelectionAlongChain
def heightTransferImplication : Prop := HeightTransfer2 → UniversalFiltrationBounds
def transferInputReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → ModelPointGeometry → FrameApproximationLawsHold → NearFixedApproxLawsHold → UniversalFiltrationBounds → UniversalLocalFactorNetworkLaws
def auxiliaryStatement : Prop := ShearFrameLaws
def transferChainReduction : Prop := ForMostGoodPrimesLawsHold → ModelPointGeometry → UniversalLocalFactorNetworkLaws → ShearFrameLaws → LocalFactorNetworkZeroExtension
def PairedWeightShearReduction : Prop := UniversalLocalFactorNetworkLaws → ShearFrameLaws → pairedWeightShearInvariance
def laminationConsequence : Prop := CoordinateShiftProfileEstimates → ProfileRenaming
def metricEstimatesReduction : Prop := ForMostGoodPrimesLawsHold → WeightedBoundEstimates → FrameApproximationLawsHold → WeightedPairingAndNormEstimates → UniversalFiltrationBounds → representationMetricEstimates
def singleStepContractionStatement : Prop := singleStepContractionLaws
def BoundedWittRepresentativesReduction : Prop := ForMostGoodPrimesLawsHold → ModelPointGeometry → FrameApproximationLawsHold → RepresentationDistanceTransfer → ShearFrameLaws → hasBoundedWittRepresentatives
def muBoundReduction : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → FrameApproximationLawsHold → RowShearEstimates → GenericFiberShearLocalFactorNetwork
def primeSelectionInputReduction : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → UniversalLocalFactorNetworkLaws → ShearFrameLaws → ProfileRenaming → representationMetricEstimates → GenericFiberShearLocalFactorNetwork → IntegralRepresentation
def heightTransferConsequence2 : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → ModelPointGeometry → FrameApproximationLawsHold → UniversalFiltrationBounds → DisjointScaleTransfer
def DisjointSupportSwaps : Prop := UniversalFiltrationBounds → UniversalLocalFactorNetworkLaws → ProfileRenaming → representationMetricEstimates → DisjointScaleTransfer → DisjointCopySystem
def upperLengthBoundStatement : Prop := upperLengthBound
def localLiouvilleStatement : Prop := localLiouvilleInequality
def chainIndexLawsStatement : Prop := layeredChainIndexLaws
def chainShearLawsReduction : Prop := layeredChainIndexLaws → layeredChainShearLaws
def layeredWeightEstimatesReduction : Prop := WeightedBoundEstimates → layeredChainIndexLaws → layeredWeightEstimates
def SupportedWeightExtensionReduction : Prop := WeightedBoundEstimates → layeredChainIndexLaws → layeredWeightEstimates → supportedWeightExtensionBound
def BoundedProductExpansionReduction : Prop := layeredChainIndexLaws → hasBoundedWittRepresentatives → LocalFactorNetworkZeroExtension → DisjointCopySystem → boundedProductExpansionExistence
def primeExistenceReduction : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → layeredChainIndexLaws → UniversalFiltrationBounds → IntegralRepresentation → ExistsGrowthPrimeAvoidingDivisor
def partialShearReduction : Prop := layeredChainIndexLaws → singleStepContractionLaws → LayeredContractionConclusion
def contractionConsequence : Prop := layeredChainIndexLaws → layeredWeightEstimates → UniversalLocalFactorNetworkLaws → ProfileRenaming → representationMetricEstimates → singleStepContractionLaws → LayeredContractionConclusion → ForwardChainAndDisplacementOfGrowth
def chainShearConsequence2 : Prop := ForMostGoodPrimesLawsHold → ModApproxDisjointSupport → layeredChainIndexLaws → layeredChainShearLaws → ProfileRenaming → RenamedShearBound
def frobeniusValueBoundReduction : Prop := BusemannDistance → layeredWeightEstimates → LocalPairingBoundOfApproxInvariance
def valueBoundConsequence : Prop := ForwardChainAndDisplacementOfGrowth → LocalPairingBoundOfApproxInvariance → NegLocalValueFunctionalBoundsOfGrowth
def frobeniusStageReduction2 : Prop := nearFixedToRelativeInvariant → IteratedLiftingWithRetainedIndices → UniversalFiltrationBounds → ForwardChainAndDisplacementOfGrowth → RenamedShearBound → NegLocalValueFunctionalBoundsOfGrowth → LocalValueUpperBoundOfGrowth
def expansionLowerBoundReduction : Prop := layeredChainIndexLaws → layeredWeightEstimates → supportedWeightExtensionBound → LocalFactorNetworkZeroExtension → ProfileRenaming → representationMetricEstimates → expansionWeightedLowerBound
def SmallShearDisplacementReduction : Prop := layeredChainIndexLaws → layeredChainShearLaws → ProfileRenaming → ForwardChainAndDisplacementOfGrowth → smallShearDisplacementExistence
def TowerPointComparisonReduction : Prop := layeredChainIndexLaws → layeredWeightEstimates → UniversalLocalFactorNetworkLaws → ProfileRenaming → representationMetricEstimates → towerPointComparisonBounds
def shearDisplacementBoundReduction : Prop := layeredChainIndexLaws → UniversalLocalFactorNetworkLaws → ShearFrameLaws → ProfileRenaming → representationMetricEstimates → towerPointShearDisplacementBound
def exponentBoundsReduction : Prop := layeredChainIndexLaws → layeredChainShearLaws → ProfileRenaming → exponentBoundsAndShearRenamings
def stabilizerLawsReduction : Prop := ModelPointGeometry → ShearFrameLaws → reductionStabilizerLaws
def weightedDegreeLowerBoundReduction : Prop := NearFixedApproxLawsHold → layeredChainIndexLaws → layeredWeightEstimates → UniversalFiltrationBounds → UniversalLocalFactorNetworkLaws → ProfileRenaming → representationMetricEstimates → weightedDegreeLowerBound
def stepValueLowerBoundReduction : Prop := NearFixedApproxLawsHold → UniversalFiltrationBounds → UniversalLocalFactorNetworkLaws → existsStepWithValueLowerBound
def frameEvaluationReduction : Prop := layeredChainIndexLaws → layeredWeightEstimates → hasBoundedWittRepresentatives → UniversalLocalFactorNetworkLaws → ProfileRenaming → representationMetricEstimates → UniversalFiltrationBounds → existsStepWithValueLowerBound → frameEvaluationExistence
def ScaledStepEstimateReduction : Prop := ForMostGoodPrimesLawsHold → ModelPointGeometry → FrameApproximationLawsHold → UniversalFiltrationBounds → scaledStepReductionEstimate
def approximationLatticeLawsReduction : Prop := ForMostGoodPrimesLawsHold → reductionApproximationLatticeLaws
def evaluationInputReduction : Prop := ForMostGoodPrimesLawsHold → layeredChainIndexLaws → ProfileRenaming → reductionApproximationLatticeLaws → LocalApproximationLatticeLaws
def frameEvaluationEstimatesReduction : Prop := UniversalLocalFactorNetworkLaws → ShearFrameLaws → pairedWeightShearInvariance → scaledStepReductionEstimate → reductionApproximationLatticeLaws → frameEvaluationReductionEstimates
def stabilizerConsequence : Prop := ForMostGoodPrimesLawsHold → reductionStabilizerLaws → LocalApproximationLatticeLaws → frameEvaluationReductionEstimates → RenamingControl
def gramUpperBoundReduction : Prop := NearFixedApproxLawsHold → UniversalFiltrationBounds → UniversalLocalFactorNetworkLaws → RenamingControl → upperLengthBound → expressionValueGramUpperBound
def RectangleThresholdReduction : Prop := WeightedBoundEstimates → layeredChainIndexLaws → UniversalLocalFactorNetworkLaws → ShearFrameLaws → ProfileRenaming → representationMetricEstimates → RectangleThreshold
def uniformityInputReduction : Prop := NearFixedApproxLawsHold → UniversalFiltrationBounds → ShearFrameLaws → RenamingControl → BoundedExpressionReduction
def StageValueLowerBoundReduction : Prop := ShearFrameLaws → LocalApproximationLatticeLaws → frameEvaluationReductionEstimates → stageValueLowerBound
def UniformityBoundsReduction : Prop := LogNormAndHouseBounds → UniversalFiltrationBounds → UniversalLocalFactorNetworkLaws → ShearFrameLaws → pairedWeightShearInvariance → GenericFiberShearLocalFactorNetwork → weightedDegreeLowerBound →
  scaledStepReductionEstimate → LocalApproximationLatticeLaws → frameEvaluationReductionEstimates →
  UniformityBounds
def LiouvilleReduction : Prop := layeredChainIndexLaws → UniversalLocalFactorNetworkLaws → ShearFrameLaws → pairedWeightShearInvariance → ProfileRenaming → representationMetricEstimates → localLiouvilleInequality → RenamingControl →
  expressionValueGramUpperBound → RectangleThreshold →
  Liouville
def frobeniusPointReductionChain : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → layeredChainIndexLaws → ProfileRenaming → LocalApproximationLatticeLaws → frameEvaluationReductionEstimates → FrobeniusPointReduction
def auxiliaryLawsStatement : Prop := ExpressionAtomBound
def constantValuationStatement2 : Prop := ConstantTaylorJetClosure → LogNormAndHouseBounds → EvaluationInput
def houseTransferReduction : Prop := LogNormAndHouseBounds → ExpressionAtomBound → BoundedCoreSlope
def pairedProcessReduction : Prop := ShearFrameLaws → ScaledShearNondegeneracyAndTranslation
def liouvilleChainImplication : Prop := ExpressionAtomBound → EvaluationInput → ScaledShearNondegeneracyAndTranslation → primeFrameExistenceAvoidingDivisors → frameEvaluationExistence → BoundedExpressionReduction →
  stageValueLowerBound → UniformityBounds → Liouville → FrobeniusPointReduction → BoundedCoreSlope →
  BoundedSlopeConclusion
def auxiliaryBaseStatement : Prop := ParameterRegimeExists
def sizeGridBoundsReduction : Prop := preliminaryHeightsStatement → sizeGridBounds
def houseConsequenceStatement : Prop := FrameReductionEstimates
def parameterConsequenceStep : Prop := FrameReductionEstimates → ContextValuationBound
def gridBaseReduction : Prop := WittHomCountBounds → sizeGridBounds → FrameReductionEstimates → GridPointsBase
def parameterAssemblyStep : Prop := FrameReductionEstimates → ContextValuationBound → GridPointsBase → IteratedSingleCoordLift → AdmissibleScaleOfFrame
def houseReduction : Prop := LogNormAndHouseBounds → FrameReductionEstimates → FrameValueContextBounds
def contextLawsReduction2 : Prop := ForMostGoodPrimesLawsHold → LogNormAndHouseBounds → FrameApproximationLawsHold → PrimeSelectionAlongChain → FrameReductionEstimates → ContextValuationBound → AdmissibleScaleOfFrame →
  FrameContextLaws

structure AuxiliaryParameterEstimates : Prop where
  finish : representationTransferReduction
  hBaseFinish : representationConsequence
  hTransferFinish : ScaleAssemblyReduction
  hPrelimFinish : CenteredLiftEstimateReduction
  hStepFinish2 : witnessReduction
  hStepFinish : heightReductionStatement
  omega_exists : monomialBasisReduction
  bounded_exponent_order_properties : weightVectorGramStatement
  hOrderAux3 : weightVectorGramConsequence
  swapAt : swapAtStep
  hBaseOrder : frameGramOrderStep
  bounded_block_shear : shearDisplacementLiftStep
  hIntermediateOrder : liftCombineStep
  hOrderTransfer : transferBoundStep
  hStageBase : baseInputStatement
  hSlopeReduction : longChainStep
  hSlopeFinish : shearChainStep
  hOrderFinish2 : liftOrderStep
  hCombinedOrder : liftCombinationStep
  hCombinedFinish : liftDoublingStep
  hIntAll : liftIterationStep
  hOrderFinish : orderedLiftStep
  hOrderConclusion : liftMergeStep
  baseProperty : consequenceOfDecrementAndBasicLifts
  hFinalOrder : chainPrimeSelectionReduction
  relabel_preserves_independence : translateIndepTransfer
  slope_estimate_of_combined_bounds : ModApproxDisjointSupport
  structureProperty : nearFixedRelativeStep
  compatibility4 : boxInvarianceStep
  transferProperty : invarianceImprovementStep
  comparisonProperty2 : weightBoundIterationStep
  bounded_filtration_laws : heightTransferImplication
  firstConsequence : transferInputReduction
  hStageInput : auxiliaryStatement
  hBaseStage : transferChainReduction
  stepConsequence : PairedWeightShearReduction
  hStageReduction : laminationConsequence
  secondConsequence : metricEstimatesReduction
  extraInput : singleStepContractionStatement
  hStepStage : BoundedWittRepresentativesReduction
  hIntermediateStep : muBoundReduction
  combinedConsequence : primeSelectionInputReduction
  slope_transfer : heightTransferConsequence2
  replicate2 : DisjointSupportSwaps
  upperBound : upperLengthBoundStatement
  towerBound5 : localLiouvilleStatement
  initialInput : chainIndexLawsStatement
  initialAux : chainShearLawsReduction
  hInitialConsequence : layeredWeightEstimatesReduction
  initialStep : SupportedWeightExtensionReduction
  initialFirstConsequence : BoundedProductExpansionReduction
  uniform_integral_group_laws : primeExistenceReduction
  initialExtraConsequence : partialShearReduction
  hLocalShift : contractionConsequence
  stage_reduction : chainShearConsequence2
  quartic_height_constant_bounds_holds : frobeniusValueBoundReduction
  secondaryConsequence : valueBoundConsequence
  hTop11 : frobeniusStageReduction2
  combinedInitialStep : expansionLowerBoundReduction
  secondarySideConsequence : SmallShearDisplacementReduction
  combinedInitialConsequence : TowerPointComparisonReduction
  combinedStepConsequence : shearDisplacementBoundReduction
  initialSideConsequence : exponentBoundsReduction
  auxiliaryStep : stabilizerLawsReduction
  hWeightedDegree2 : weightedDegreeLowerBoundReduction
  firstStepConsequence : stepValueLowerBoundReduction
  hFrameEvaluation : frameEvaluationReduction
  linkedConsequence : ScaledStepEstimateReduction
  jointInput : approximationLatticeLawsReduction
  initialJointConsequence : evaluationInputReduction
  linkedStepConsequence : frameEvaluationEstimatesReduction
  jointConclusion : stabilizerConsequence
  upperBoundConsequence : gramUpperBoundReduction
  corner : RectangleThresholdReduction
  independentConsequence : uniformityInputReduction
  jointStepConsequence : StageValueLowerBoundReduction
  congruence : UniformityBoundsReduction
  liouville : LiouvilleReduction
  reduction : frobeniusPointReductionChain
  first_ingredient : auxiliaryLawsStatement
  second_ingredient : constantValuationStatement2
  pairedConsequence : houseTransferReduction
  hPairedProcess : pairedProcessReduction
  hCombinedIngredients : liouvilleChainImplication
  hStageAux : auxiliaryBaseStatement
  hStageData : sizeGridBoundsReduction
  stepOne : houseConsequenceStatement
  hPullbackAux2 : parameterConsequenceStep
  hCountingStage : gridBaseReduction
  hCombinedStage : parameterAssemblyStep
  hPullbackInput : houseReduction
  hStepConclusion3 : contextLawsReduction2

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
