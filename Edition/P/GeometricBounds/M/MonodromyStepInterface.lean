/- Reading edition
Lists implication statements linking root charts, large-root uniformization, frames, edge
labelings, local maps and Puiseux monodromy, bundling them into a structure that yields
the final monodromy conclusions.
-/

import P.GeometricBounds.M.MonodromyLiftAndLocalMapAxioms

namespace ArithmeticCore.MilnorWood2.RootMonodromy
open Order Monodromy OrderedLevels

def TransportMonodromyStep : Prop := LocalTransportCoverExistence → transportMonodromyProperties

def InversionLiftStep : Prop := AdjacentSwapLiftProperties → AdjacentInversionInduction → PermutationLiftExists

def RootChartStep : Prop := PermutationLiftExists → monicPolynomialRootFacts → rootChartExists

def PuiseuxStep : Prop := monicPolynomialRootFacts → puiseuxRootParametrization

def CircleFactorizationStep : Prop := transportMonodromyProperties → monicPolynomialRootFacts → MonodromyFixesSplits → columnRotationMonodromy → circleMonodromyFactorization

def LargeRootStep : Prop := monicPolynomialRootFacts → largeRootUniformization

def RootCoveringStep : Prop := monicPolynomialRootFacts → largeRootUniformization → RootCoveringProps

def FrameExistenceStep2 : Prop := largeRootUniformization → RootCoveringProps → FramesExist

def CrossRatioStep : Prop := RootCoveringProps → FrameMonodromyProps

def LocalCycleStep : Prop := RootCoveringProps → FrameMonodromyProps → frameLocalCycleStructure

def LocallyConstantStep : Prop := RootCoveringProps → FrameMonodromyProps → frameLocallyConstantExtension

def ScalePropertiesOfCells : Prop := monicPolynomialRootFacts → ScaleActionProps

def BoundaryPropagationStep : Prop := BoxEstimates → RootCoveringProps → BranchCountFromCuspCharts

def EdgeLabelingStep : Prop := MonodromyConclusions → RootCoveringProps → FrameMonodromyProps → frameLocalCycleStructure → edgeLabelingExists

def EdgeCompatibilityStep : Prop := MonodromyConclusions → RootCoveringProps → FrameMonodromyProps → edgeLabelingLocallyCompatible

def LocalMapStep : Prop := MonodromyConclusions → LocalTransportCoverExistence → edgeLabelingLocallyCompatible → localMapExists

def RotatedSplitStep : Prop := monicPolynomialRootFacts → RootCoveringProps → ScaleActionProps → rotatedSplitDataExists

def ColumnDecompositionStep : Prop := MonodromyConclusions → monicPolynomialRootFacts → RootCoveringProps → FrameMonodromyProps → frameLocalCycleStructure → columnDecompositionProperty

def BlockPreservationStep : Prop := MonodromyFixesSplits → columnMonodromyPreservesBlocks

def EstimatesStep : Prop := RootCoveringProps → HolomorphicFrameExpansion

def CutOutDegreeStep : Prop := MonodromyConclusions → monicPolynomialRootFacts → RootCoveringProps → FrameMonodromyProps → frameLocalCycleStructure → frameLocallyConstantExtension → HolomorphicFrameExpansion → LocalFrameComponentSeparation

def FamilyEdgeStep : Prop := MonodromyConclusions → columnDecompositionProperty → LocalFrameComponentSeparation → nondegenerateFamilyEdgeProperty

def MatchedTrivialityStep : Prop := MonodromyConclusions → transportMonodromyProperties → ScaleActionProps → liftMonodromyProperties → edgeLabelingLocallyCompatible → rotatedSplitDataExists → columnDecompositionProperty → columnMonodromyPreservesBlocks → localMapTrivialNearMatched

def HomotopyInvarianceStep : Prop := monicPolynomialRootFacts → liftMonodromyProperties → ConvexDomainLiftExists → CoveringLiftEndpointContinuity → localMapTrivialNearMatched → localMapHomotopyInvariant

def RotationShiftStep : Prop := transportMonodromyProperties → monicPolynomialRootFacts → MonodromyFixesSplits → columnRotationMonodromy → ScaleActionProps → liftMonodromyProperties → rotatedSplitDataExists → columnDecompositionProperty → columnMonodromyPreservesBlocks → nondegenerateFamilyEdgeProperty → localMapRotationShift

def DegenerationNontrivialStep : Prop := MonodromyConclusions → transportMonodromyProperties → puiseuxRootParametrization → circleMonodromyFactorization → ScaleActionProps → liftMonodromyProperties → rotatedSplitDataExists → columnDecompositionProperty → localMapNontrivialAtDegeneration

def PuiseuxMonodromyStep : Prop := ScaleActionProps → liftMonodromyProperties → localMapTrivialNearMatched → localMapHomotopyInvariant → localMapRotationShift → localMapNontrivialAtDegeneration → localMapPuiseuxMonodromy

def FinalMonodromyStep : Prop := rootChartExists → FramesExist → edgeLabelingExists → towerPullbackProperty → localMapExists → localMapPuiseuxMonodromy → TowerBoundsFromAdaptedLiftGrowth

structure AuxiliaryParameterEstimates : Prop where
  hOrderData : TransportMonodromyStep
  liftStmt : InversionLiftStep
  hCells : monicPolynomialRootFacts
  hCellComparison : RootChartStep
  columnExchange : MonodromyFixesSplits
  hCellInput : columnRotationMonodromy
  puiseux_root_parametrization : PuiseuxStep
  nested : CircleFactorizationStep
  infinity : LargeRootStep
  hCellsAtInfinity : RootCoveringStep
  frameExists3 : FrameExistenceStep2
  hInfinityStep : CrossRatioStep
  hInfinityComparison : LocalCycleStep
  hInfinityAux : LocallyConstantStep
  systemScaling : ScalePropertiesOfCells
  pointwise_consequence_of_curve_inputs : BoundaryPropagationStep
  hLocalInput7 : liftMonodromyProperties
  hGlobalInput3 : towerPullbackProperty
  hInfinityEstimate : EdgeLabelingStep
  hInfinityReduction : EdgeCompatibilityStep
  hOrderReduction : LocalMapStep
  rotatedSplit : RotatedSplitStep
  hCellReduction : ColumnDecompositionStep
  hShearInput : BlockPreservationStep
  estimates5 : EstimatesStep
  separated : CutOutDegreeStep
  hSeparatedReduction : FamilyEdgeStep
  hShearEstimate2 : MatchedTrivialityStep
  hLevelEstimate3 : HomotopyInvarianceStep
  hSeparatedEstimate : RotationShiftStep
  hNestedEstimate : DegenerationNontrivialStep
  hCombinedEstimate6 : PuiseuxMonodromyStep
  hFinalEstimate4 : FinalMonodromyStep

theorem monodromy_inputs_of_steps (additionLawsExistIff : BoxEstimates) (o : Order.AuxiliaryParameterEstimates) (monodromy_package_assembled : MonodromyConclusions) (convexLift : ConvexDomainLiftExists)
    (endpointContinuity : CoveringLiftEndpointContinuity) (h : AuxiliaryParameterEstimates) : TowerBoundsFromAdaptedLiftGrowth ∧ BranchCountFromCuspCharts ∧ RootCoveringProps ∧ ScaleActionProps ∧ monicPolynomialRootFacts := by
  have hOrderBase2 : Order.AdjacentSwapLiftProperties := o.hOrderBase2
  have hOrderStep : Order.AdjacentInversionInduction := o.hOrderStep
  have hOrderInput2 : Order.LocalTransportCoverExistence := o.hOrderInput2
  have hOrderData : transportMonodromyProperties := h.hOrderData hOrderInput2
  have liftStmt : PermutationLiftExists := h.liftStmt hOrderBase2 hOrderStep
  have hCells : monicPolynomialRootFacts := h.hCells
  have hCellComparison : rootChartExists := h.hCellComparison liftStmt hCells
  have columnExchange : MonodromyFixesSplits := h.columnExchange
  have hCellInput : columnRotationMonodromy := h.hCellInput
  have puiseux_root_parametrization : puiseuxRootParametrization := h.puiseux_root_parametrization hCells
  have nested : circleMonodromyFactorization := h.nested hOrderData hCells columnExchange hCellInput
  have infinity : largeRootUniformization := h.infinity hCells
  have hCellsAtInfinity : RootCoveringProps := h.hCellsAtInfinity hCells infinity
  have frameExists3 : FramesExist := h.frameExists3 infinity hCellsAtInfinity
  have hInfinityStep : FrameMonodromyProps := h.hInfinityStep hCellsAtInfinity
  have hInfinityComparison : frameLocalCycleStructure := h.hInfinityComparison hCellsAtInfinity hInfinityStep
  have hInfinityAux : frameLocallyConstantExtension := h.hInfinityAux hCellsAtInfinity hInfinityStep
  have systemScaling : ScaleActionProps := h.systemScaling hCells
  have pointwise_consequence_of_curve_inputs : BranchCountFromCuspCharts := h.pointwise_consequence_of_curve_inputs additionLawsExistIff hCellsAtInfinity
  have hLocalInput7 : liftMonodromyProperties := h.hLocalInput7
  have hGlobalInput3 : towerPullbackProperty := h.hGlobalInput3
  have hInfinityEstimate : edgeLabelingExists := h.hInfinityEstimate monodromy_package_assembled hCellsAtInfinity hInfinityStep hInfinityComparison
  have hInfinityReduction : edgeLabelingLocallyCompatible := h.hInfinityReduction monodromy_package_assembled hCellsAtInfinity hInfinityStep
  have hOrderReduction : localMapExists := h.hOrderReduction monodromy_package_assembled hOrderInput2 hInfinityReduction
  have rotatedSplit : rotatedSplitDataExists := h.rotatedSplit hCells hCellsAtInfinity systemScaling
  have hCellReduction : columnDecompositionProperty := h.hCellReduction monodromy_package_assembled hCells hCellsAtInfinity hInfinityStep hInfinityComparison
  have hShearInput : columnMonodromyPreservesBlocks := h.hShearInput columnExchange
  have estimates5 : HolomorphicFrameExpansion := h.estimates5 hCellsAtInfinity
  have separated : LocalFrameComponentSeparation := h.separated monodromy_package_assembled hCells hCellsAtInfinity hInfinityStep hInfinityComparison hInfinityAux estimates5
  have hSeparatedReduction : nondegenerateFamilyEdgeProperty := h.hSeparatedReduction monodromy_package_assembled hCellReduction separated
  have hShearEstimate2 : localMapTrivialNearMatched := h.hShearEstimate2 monodromy_package_assembled hOrderData systemScaling hLocalInput7 hInfinityReduction rotatedSplit hCellReduction hShearInput
  have hLevelEstimate3 : localMapHomotopyInvariant := h.hLevelEstimate3 hCells hLocalInput7 convexLift endpointContinuity hShearEstimate2
  have hSeparatedEstimate : localMapRotationShift := h.hSeparatedEstimate hOrderData hCells columnExchange hCellInput systemScaling hLocalInput7 rotatedSplit hCellReduction hShearInput hSeparatedReduction
  have hNestedEstimate : localMapNontrivialAtDegeneration := h.hNestedEstimate monodromy_package_assembled hOrderData puiseux_root_parametrization nested systemScaling hLocalInput7 rotatedSplit hCellReduction
  have hCombinedEstimate6 : localMapPuiseuxMonodromy := h.hCombinedEstimate6 systemScaling hLocalInput7 hShearEstimate2 hLevelEstimate3 hSeparatedEstimate hNestedEstimate
  have hFinalEstimate4 : TowerBoundsFromAdaptedLiftGrowth := h.hFinalEstimate4 hCellComparison frameExists3 hInfinityEstimate hGlobalInput3 hOrderReduction hCombinedEstimate6
  exact ⟨hFinalEstimate4, pointwise_consequence_of_curve_inputs, hCellsAtInfinity, systemScaling, hCells⟩

end ArithmeticCore.MilnorWood2.RootMonodromy
