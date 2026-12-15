/- Reading edition
Organizes the analytic and geometric implications needed to derive slice extension and
fiber interpolation from a collection of foundational assumptions.
-/

import P.GeometricBounds.W.WeightedDbarAndSliceExtensionStatements

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension
open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

structure GaloisBasis : Prop where
  leviForm2 : leviFormCalculus
  holomorphic_criterion : holomorphicMeanValueAndMontel
  first : FirstOrderComplexCalculus
  second : SecondOrderComplexCalculus

structure CoverAnalysisFoundations : Prop extends GaloisBasis where
  germ : UniversalCoverGermFacts
  mass : UniversalCoverMeasureFacts
  form : ChartPrimality

def DeriveSecondOrderCalculus : Prop := FirstOrderComplexCalculus → SecondOrderComplexCalculus

def DeriveWholeSpaceTwistedEstimate : Prop := GaloisBasis → weakHormanderBasicEstimate → WholeSpaceTwistedEstimate

def LocalizeTwistedEstimate : Prop := GaloisBasis → WholeSpaceTwistedEstimate → OpenSetTwistedEstimate

def DerivePlurisubharmonicBarrier : Prop := GaloisBasis → PlurisubharmonicBarrierExistence

def DeriveControlledTwistCutoff : Prop := GaloisBasis → PlurisubharmonicBarrierExistence → ControlledTwistCutoff

def DeriveTwistWeightBounds : Prop := GaloisBasis → TwistedWeightEstimates

def DeriveRegularizedLogLeviFormulas : Prop := GaloisBasis → RegularizedLogLeviFormulas

def CutoffConstructionStep : Prop := GaloisBasis → CutOutInWeight2

def DerivePolynomialExhaustion : Prop := GaloisBasis → PolynomialComplementExhaustion

def PointwiseEstimateStep : Prop := GaloisBasis → PointwiseWeightedPairingEstimate

def DeriveCoverGermFacts : Prop := GaloisBasis → UniversalCoverGermFacts

def CoverMeasureFactsOfGerms : Prop := UniversalCoverGermFacts → UniversalCoverMeasureFacts

def ChartPrimalityStep : Prop := GaloisBasis → UniversalCoverGermFacts → ChartPrimality

def LiftTwistedEstimateToCover : Prop := CoverAnalysisFoundations → ConvexSupportDecomposition → OpenSetTwistedEstimate → CoverTwistedEstimate

def WeightedProjectionStep : Prop := CoverAnalysisFoundations → weightedL2Solvability → WeightedProjectionEstimate

def DeriveWeightedDualEstimate : Prop := CoverAnalysisFoundations → ControlledTwistCutoff → WeightedProjectionEstimate → CoverTwistedEstimate → PointwiseWeightedPairingEstimate → WeightedDivergenceDualEstimate

def DeriveWeakDbarSolution : Prop := CoverAnalysisFoundations → L2Representation → WeakDbarSolutionOfDualEstimate

def RegularityStep : Prop := CoverAnalysisFoundations → weylLemmaDbar → Regular2

def DeriveWeightedDbarSolvability : Prop := CoverAnalysisFoundations → TwistedWeightEstimates → WeightedDivergenceDualEstimate → WeakDbarSolutionOfDualEstimate → Regular2 → WeightedDbarSolvability

def BaseComparisonStep : Prop := CoverAnalysisFoundations → AffineGraphEstimates → SliceNeighborhoodExtension

def DeriveTubeCutoffCorrection : Prop := CoverAnalysisFoundations → AffineGraphEstimates → CutOutInWeight2 → RegularizedLogLeviFormulas → HolomorphicCutoffEstimate

def DeriveTubeToGlobalExtension : Prop := CoverAnalysisFoundations → AffineGraphEstimates → RegularizedLogLeviFormulas → HolomorphicCutoffEstimate → WeightedDbarSolvability → TubeToGlobalExtension

def DeriveRelativelyCompactExtension : Prop := CoverAnalysisFoundations → AffineGraphEstimates → RegularizedLogLeviFormulas → SliceNeighborhoodExtension → TubeToGlobalExtension → RelativelyCompactSliceExtension

def DeriveCoverNormalFamily : Prop := CoverAnalysisFoundations → DiagonalSubsequencePrinciple → LocallyBoundedHolomorphicSubsequence

def WeightedSubsequenceStep : Prop := CoverAnalysisFoundations → LocallyBoundedHolomorphicSubsequence → WeightedHolomorphicSubsequence

def ExtendByPolynomialExhaustion : Prop := CoverAnalysisFoundations → PolynomialComplementExhaustion → RelativelyCompactSliceExtension → WeightedHolomorphicSubsequence → PolynomialComplementSliceExtension

def DeriveMeasuredCoverModel : Prop := UniversalCoverGermFacts → BranchedDomainBasicProperties → MeasureAndSpanFacts → SchemeSetting2

def DeriveSliceTransfer : Prop := AffineGraphEstimates → SliceHolomorphyAndMassTransfer

def TransferWeightedSliceExtension : Prop := CoverAnalysisFoundations → AffineGraphEstimates → RegularizedLogLeviFormulas → RegularizedWeightSupremum → SchemeSetting2 → SliceHolomorphyAndMassTransfer → PolynomialComplementSliceExtension →
    L2ExtensionFromSlice

def DeriveFiberInterpolation : Prop := AffineGraphEstimates → GenericSliceProperties → L2ExtensionFromSlice → PointwiseL2Interpolation

structure AuxiliaryParameterEstimates : Prop where
  firstOrderCalculus : FirstOrderComplexCalculus
  secondOrderCalculus : DeriveSecondOrderCalculus
  boundedSlope : DeriveWholeSpaceTwistedEstimate
  partitionInput : LocalizeTwistedEstimate
  partition : ConvexSupportDecomposition
  smoothTransitionPrimitive : DerivePlurisubharmonicBarrier
  towerInput : DeriveControlledTwistCutoff
  towerBound3 : DeriveTwistWeightBounds
  growthBound : DeriveRegularizedLogLeviFormulas
  cut : CutoffConstructionStep
  fixedPointInput : DerivePolynomialExhaustion
  almostFixedPoint : AffineGraphEstimates
  density : RegularizedWeightSupremum
  project : weightedL2Solvability
  compactnessInput : L2Representation
  diagonal : DiagonalSubsequencePrinciple
  localInput8 : PointwiseEstimateStep
  germFacts : DeriveCoverGermFacts
  leftBase : CoverMeasureFactsOfGerms
  formNormalization : ChartPrimalityStep
  partitionStep : LiftTwistedEstimateToCover
  decompose : WeightedProjectionStep
  combineStep : DeriveWeightedDualEstimate
  regularStep : DeriveWeakDbarSolution
  regular : RegularityStep
  normQuasiperiods : DeriveWeightedDbarSolvability
  sliceExtension : BaseComparisonStep
  offCoordinateLift : DeriveTubeCutoffCorrection
  towerStep : DeriveTubeToGlobalExtension
  towerRefine : DeriveRelativelyCompactExtension
  diagonalSequence : DeriveCoverNormalFamily
  limit : WeightedSubsequenceStep
  limitStep : ExtendByPolynomialExhaustion
  scheme_geometric_inputs : DeriveMeasuredCoverModel
  extensionStep : DeriveSliceTransfer
  extension : TransferWeightedSliceExtension
  l2_extension_estimate : DeriveFiberInterpolation

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates) (leviCalculus : leviFormCalculus) (meanValueMontel : holomorphicMeanValueAndMontel)
    (hormanderEstimate : weakHormanderBasicEstimate) (weylDbar : weylLemmaDbar) (chartLocalization : BranchedDomainBasicProperties) (measureSpanFacts : MeasureAndSpanFacts)
    (frameRigidity : GenericSliceProperties) : L2ExtensionFromSlice ∧ PointwiseL2Interpolation := by
  have firstOrderCalculus : FirstOrderComplexCalculus := s.firstOrderCalculus
  have secondOrderCalculus : SecondOrderComplexCalculus := s.secondOrderCalculus firstOrderCalculus
  have hData : GaloisBasis := ⟨leviCalculus, meanValueMontel, firstOrderCalculus, secondOrderCalculus⟩
  have boundedSlope : WholeSpaceTwistedEstimate := s.boundedSlope hData hormanderEstimate
  have partitionInput : OpenSetTwistedEstimate := s.partitionInput hData boundedSlope
  have partition : ConvexSupportDecomposition := s.partition
  have smoothTransitionPrimitive : PlurisubharmonicBarrierExistence := s.smoothTransitionPrimitive hData
  have towerInput : ControlledTwistCutoff := s.towerInput hData smoothTransitionPrimitive
  have towerBound3 : TwistedWeightEstimates := s.towerBound3 hData
  have growthBound : RegularizedLogLeviFormulas := s.growthBound hData
  have cut : CutOutInWeight2 := s.cut hData
  have fixedPointInput : PolynomialComplementExhaustion := s.fixedPointInput hData
  have almostFixedPoint : AffineGraphEstimates := s.almostFixedPoint
  have density : RegularizedWeightSupremum := s.density
  have project : weightedL2Solvability := s.project
  have compactnessInput : L2Representation := s.compactnessInput
  have diagonal : DiagonalSubsequencePrinciple := s.diagonal
  have localInput8 : PointwiseWeightedPairingEstimate := s.localInput8 hData
  have germFacts : UniversalCoverGermFacts := s.germFacts hData
  have leftBase : UniversalCoverMeasureFacts := s.leftBase germFacts
  have formNormalization : ChartPrimality := s.formNormalization hData germFacts
  have hPackage : CoverAnalysisFoundations := ⟨hData, germFacts, leftBase, formNormalization⟩
  have partitionStep : CoverTwistedEstimate := s.partitionStep hPackage partition partitionInput
  have decompose : WeightedProjectionEstimate := s.decompose hPackage project
  have combineStep : WeightedDivergenceDualEstimate := s.combineStep
    hPackage towerInput decompose partitionStep localInput8
  have regularStep : WeakDbarSolutionOfDualEstimate := s.regularStep hPackage compactnessInput
  have regular : Regular2 := s.regular hPackage weylDbar
  have normQuasiperiods : WeightedDbarSolvability := s.normQuasiperiods
    hPackage towerBound3 combineStep regularStep regular
  have sliceExtension : SliceNeighborhoodExtension := s.sliceExtension hPackage almostFixedPoint
  have offCoordinateLift : HolomorphicCutoffEstimate := s.offCoordinateLift hPackage almostFixedPoint cut growthBound
  have towerStep : TubeToGlobalExtension := s.towerStep
    hPackage almostFixedPoint growthBound offCoordinateLift normQuasiperiods
  have towerRefine : RelativelyCompactSliceExtension := s.towerRefine
    hPackage almostFixedPoint growthBound sliceExtension towerStep
  have diagonalSequence : LocallyBoundedHolomorphicSubsequence := s.diagonalSequence hPackage diagonal
  have limit : WeightedHolomorphicSubsequence := s.limit hPackage diagonalSequence
  have limitStep : PolynomialComplementSliceExtension := s.limitStep hPackage fixedPointInput towerRefine limit
  have scheme_geometric_inputs : SchemeSetting2 := s.scheme_geometric_inputs germFacts chartLocalization measureSpanFacts
  have extensionStep : SliceHolomorphyAndMassTransfer := s.extensionStep almostFixedPoint
  have extension : L2ExtensionFromSlice := s.extension
    hPackage almostFixedPoint growthBound density scheme_geometric_inputs extensionStep limitStep
  have l2_extension_estimate : PointwiseL2Interpolation := s.l2_extension_estimate almostFixedPoint frameRigidity extension
  exact ⟨extension, l2_extension_estimate⟩

end ArithmeticCore.MilnorWood2.TensorValuationExtension
