/- Reading edition
Defines the intermediate implications linking marked polynomial and branch properties to
monodromy criteria and assembles them into a tower existence result.
-/

import P.GeometricBounds.M.MarkedBranchDataAndMonodromy
import P.GeometricBounds.W.WordMonodromyStepAssembly

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
open Order Monodromy OrderedLevels RootMonodromy
open WordMonodromy (StepConclusions)

structure CellDecompositionInputs : Prop where
  monodromy_package_assembled : MonodromyConclusions
  hOrderInput2 : LocalTransportCoverExistence
  hOrderData : transportMonodromyProperties
  hCells : monicPolynomialRootFacts
  hCellComparison : rootChartExists
  columnExchange : MonodromyFixesSplits
  hCellInput : columnRotationMonodromy
  puiseux_root_parametrization : puiseuxRootParametrization
  nested : circleMonodromyFactorization
  hCellsAtInfinity : RootCoveringProps
  frameExists3 : FramesExist
  hInfinityStep : FrameMonodromyProps
  systemScaling : ScaleActionProps
  hLocalInput7 : liftMonodromyProperties
  hGlobalInput3 : towerPullbackProperty
  hInfinityEstimate : edgeLabelingExists
  hCellReduction : columnDecompositionProperty
  hSeparatedReduction : nondegenerateFamilyEdgeProperty
  convexLift : ConvexDomainLiftExists
  endpointContinuity : CoveringLiftEndpointContinuity

def CombinedPolynomialStep : Prop := CellDecompositionInputs → CombinedPolynomialProperties

def MarkedScalingStep : Prop := CellDecompositionInputs → MarkedScalingProperties

def RightLimitSheetStabilityStep : Prop := CellDecompositionInputs → RightLimitSheetStability

def MarkedBranchDataExistenceStep : Prop := CellDecompositionInputs → CombinedPolynomialProperties → RightLimitSheetStability → MarkedBranchDataExistence

def MarkedBranchTransportStep : Prop := CellDecompositionInputs → StepConclusions → CombinedPolynomialProperties → MarkedBranchTransportProperties

def MarkedBranchCompatibilityStep : Prop := CellDecompositionInputs → StepConclusions → RightLimitSheetStability → MarkedBranchTransportProperties → MarkedBranchCompatibility

def LocalMonodromyTowerStep : Prop := CellDecompositionInputs → StepConclusions → MarkedBranchTransportProperties → MarkedBranchCompatibility → LocalMonodromyTowerExistence

def RotatedMarkedCutStep : Prop := CellDecompositionInputs → RotatedMarkedCutExistence

def ColumnProductInvarianceStep : Prop := CellDecompositionInputs → ColumnProductMonodromyInvariance

def NearbyMarkedColumnStep : Prop := CellDecompositionInputs → NearbyMarkedColumnProperties

def SameOrbitMarkedEqualityStep : Prop := CellDecompositionInputs → RightLimitSheetStability → MarkedBranchTransportProperties → NearbyMarkedColumnProperties → SameOrbitForcesMarkedPointEquality

def SimplePointLabelEqualityStep : Prop := CellDecompositionInputs → RightLimitSheetStability → EqualSimplePointsGiveEqualLabels

def ColumnClosureCriterionStep : Prop := CellDecompositionInputs → StepConclusions → NearbyMarkedColumnProperties → SameOrbitForcesMarkedPointEquality → EqualSimplePointsGiveEqualLabels → ColumnClosureCriterion

def AdaptedColumnPrefixStep : Prop := CellDecompositionInputs → StepConclusions → MarkedBranchTransportProperties → NearbyMarkedColumnProperties → AdaptedColumnPrefixExistence

def LocalTrivialMonodromyStep : Prop := CellDecompositionInputs → MarkedScalingProperties → MarkedBranchTransportProperties → MarkedBranchCompatibility → RotatedMarkedCutExistence → ColumnProductMonodromyInvariance → NearbyMarkedColumnProperties
    → ColumnClosureCriterion → LocalTrivialMonodromy

def MonodromyHomotopyTransferStep : Prop := CellDecompositionInputs → LocalTrivialMonodromy → MonodromyHomotopyTransfer

def ScaledCircleMonodromyShiftStep : Prop := CellDecompositionInputs → CombinedPolynomialProperties → MarkedScalingProperties → MarkedBranchTransportProperties → RotatedMarkedCutExistence → ColumnProductMonodromyInvariance → NearbyMarkedColumnProperties →
    AdaptedColumnPrefixExistence → ScaledCircleMonodromyShift

def DegenerationMonodromyStep : Prop := CellDecompositionInputs → StepConclusions → CombinedPolynomialProperties → MarkedScalingProperties → MarkedBranchTransportProperties → RotatedMarkedCutExistence → NearbyMarkedColumnProperties →
    ColumnClosureCriterion → DegenerationNontrivialMonodromy

def MarkedMonodromyCriterionStep : Prop := CellDecompositionInputs → MarkedScalingProperties → LocalTrivialMonodromy → MonodromyHomotopyTransfer → ScaledCircleMonodromyShift → DegenerationNontrivialMonodromy → MarkedModelMonodromyCriterion

def MarkedGrowthToTowerStep : Prop := CellDecompositionInputs → MarkedBranchDataExistence → LocalMonodromyTowerExistence → MarkedModelMonodromyCriterion → MarkedModelGrowthToTower

structure AuxiliaryParameterEstimates : Prop where
  hCurveBase : CombinedPolynomialStep
  hCurveAux2 : MarkedScalingStep
  hCurveInput3 : RightLimitSheetStabilityStep
  hCombinedInput6 : MarkedBranchDataExistenceStep
  hBaseStep4 : MarkedBranchTransportStep
  hInputStep : MarkedBranchCompatibilityStep
  hCombinedStep2 : LocalMonodromyTowerStep
  hCurveEstimate : RotatedMarkedCutStep
  hFixed34 : ColumnProductInvarianceStep
  hCurveData3 : NearbyMarkedColumnStep
  hDataStep : SameOrbitMarkedEqualityStep
  hInputConsequence : SimplePointLabelEqualityStep
  hDataConclusion : ColumnClosureCriterionStep
  hBaseData7 : AdaptedColumnPrefixStep
  hStepEstimate4 : LocalTrivialMonodromyStep
  hEstimateConsequence2 : MonodromyHomotopyTransferStep
  hFixedEstimate : ScaledCircleMonodromyShiftStep
  curveBound : DegenerationMonodromyStep
  hCombinedEstimate5 : MarkedMonodromyCriterionStep
  marked_model_growth_to_tower : MarkedGrowthToTowerStep

theorem AuxiliaryParameterEstimates.top (h : AuxiliaryParameterEstimates) (cell_decomposition_inputs_assembled : CellDecompositionInputs) (word_monodromy_properties : StepConclusions) : MarkedModelGrowthToTower := by
  have hCurveBase : CombinedPolynomialProperties := h.hCurveBase cell_decomposition_inputs_assembled
  have hCurveAux2 : MarkedScalingProperties := h.hCurveAux2 cell_decomposition_inputs_assembled
  have hCurveInput3 : RightLimitSheetStability := h.hCurveInput3 cell_decomposition_inputs_assembled
  have hCombinedInput6 : MarkedBranchDataExistence := h.hCombinedInput6 cell_decomposition_inputs_assembled hCurveBase hCurveInput3
  have hBaseStep4 : MarkedBranchTransportProperties := h.hBaseStep4 cell_decomposition_inputs_assembled word_monodromy_properties hCurveBase
  have hInputStep : MarkedBranchCompatibility := h.hInputStep cell_decomposition_inputs_assembled word_monodromy_properties hCurveInput3 hBaseStep4
  have hCombinedStep2 : LocalMonodromyTowerExistence := h.hCombinedStep2 cell_decomposition_inputs_assembled word_monodromy_properties hBaseStep4 hInputStep
  have hCurveEstimate : RotatedMarkedCutExistence := h.hCurveEstimate cell_decomposition_inputs_assembled
  have hFixed34 : ColumnProductMonodromyInvariance := h.hFixed34 cell_decomposition_inputs_assembled
  have hCurveData3 : NearbyMarkedColumnProperties := h.hCurveData3 cell_decomposition_inputs_assembled
  have hDataStep : SameOrbitForcesMarkedPointEquality := h.hDataStep cell_decomposition_inputs_assembled hCurveInput3 hBaseStep4 hCurveData3
  have hInputConsequence : EqualSimplePointsGiveEqualLabels := h.hInputConsequence cell_decomposition_inputs_assembled hCurveInput3
  have hDataConclusion : ColumnClosureCriterion := h.hDataConclusion cell_decomposition_inputs_assembled word_monodromy_properties hCurveData3 hDataStep hInputConsequence
  have hBaseData7 : AdaptedColumnPrefixExistence := h.hBaseData7 cell_decomposition_inputs_assembled word_monodromy_properties hBaseStep4 hCurveData3
  have hStepEstimate4 : LocalTrivialMonodromy := h.hStepEstimate4 cell_decomposition_inputs_assembled hCurveAux2 hBaseStep4 hInputStep hCurveEstimate
    hFixed34 hCurveData3 hDataConclusion
  have hEstimateConsequence2 : MonodromyHomotopyTransfer := h.hEstimateConsequence2 cell_decomposition_inputs_assembled hStepEstimate4
  have hFixedEstimate : ScaledCircleMonodromyShift := h.hFixedEstimate cell_decomposition_inputs_assembled hCurveBase hCurveAux2 hBaseStep4 hCurveEstimate hFixed34
    hCurveData3 hBaseData7
  have curveBound : DegenerationNontrivialMonodromy := h.curveBound cell_decomposition_inputs_assembled word_monodromy_properties hCurveBase hCurveAux2 hBaseStep4 hCurveEstimate hCurveData3
    hDataConclusion
  have hCombinedEstimate5 : MarkedModelMonodromyCriterion := h.hCombinedEstimate5 cell_decomposition_inputs_assembled hCurveAux2 hStepEstimate4 hEstimateConsequence2 hFixedEstimate curveBound
  have marked_model_growth_to_tower : MarkedModelGrowthToTower := h.marked_model_growth_to_tower cell_decomposition_inputs_assembled hCombinedInput6 hCombinedStep2 hCombinedEstimate5
  exact marked_model_growth_to_tower

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
