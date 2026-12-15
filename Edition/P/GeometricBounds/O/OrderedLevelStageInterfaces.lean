/- Reading edition
Defines the propositional interfaces for each stage of the ordered level argument, bundles
them into a structure, and shows these stages together yield the combined level
conclusions.
-/

import P.GeometricBounds.M.MonodromyAndLiftingHypotheses

namespace ArithmeticCore.MilnorWood2.OrderedLevels
open Order ArithmeticModel

def DiscPullbackStep : Prop := BoxEstimates → DiscAndPullbackCompatibility

def LoopPeriodStep : Prop := BoxEstimates → FiberTraceDifferentialEstimates → LoopPeriodErrorBound → LoopMonodromyIntegralBound

def BoundaryPeriodStep : Prop := BoxEstimates → FiberTraceDifferentialEstimates → BoundaryIntegralDecomposition → LoopMonodromyIntegralBound → CuspMonodromySumBound

def ConnectionGaugeStep : Prop := BoxEstimates → CurveLiftedSectionFacts → EquivariantPotentialExistence → ConnectionFromGauge → FiberTraceDifferentialEstimates → TotalPeriodBoundOfCurlBound → CuspMonodromySumBound → MonodromyDegreeBound

def ShrinkBoundStep : Prop := BoxEstimates → FiniteExceptionalFibers → FiniteFiberRemovalPreservesDegree → MonodromyDegreeBound → DegreeDoublingBound

def LimitBoundStep : Prop := BoxEstimates → WeightedFiberBoundFromCompactSet → FiniteDimensionalFiberPeakBound → Order.NonvanishingLimitCriterion → TowerCoverProperties → DimensionGrowthGivesSection

def TowerBoundStep : Prop := BoxEstimates → PrincipalCoverLocalSections → NonzeroLiftsOnOpenSet → TowerCoverProperties → DiscAndPullbackCompatibility → DegreeDoublingBound → DimensionGrowthGivesSection → TowerBoundFromMonodromy

def RootControlStep : Prop := BoxEstimates → DiscAndPullbackCompatibility → ConstancyFromRootControl

def PlaneLiftStep : Prop := LocalTransportCoverExistence → TrivialMonodromyPunctureLift → ConvexDomainLiftExists

def ConvexLiftStep : Prop := ConvexDomainLiftExists → CoveringLiftEndpointContinuity → MultivariableLiftExists

def ChartExportStep : Prop := BoxEstimates → DiscAndPullbackCompatibility → MonomialCurveGrowth

def AuxExportStep : Prop := BoxEstimates → DiscAndPullbackCompatibility → CurveGermFactorsThroughChart

def CombinedExportStep : Prop := MultivariableLiftExists → MonomialCurveGrowth → LocalMonodromyConjugacy

def DualCombinedStep : Prop := TowerCoverProperties → MonomialCurveGrowth → CurveGermFactorsThroughChart → LocalMonodromyConjugacy → EllipticObstructionFromCharts

def FinalBoundStep : Prop := BoxEstimates → CommonChartDomainFacts → WeightedLocalPointwiseBound → TowerCoverProperties → MultivariableLiftExists → MonomialCurveGrowth → SectionsAbsorbedFromCharts

structure AuxiliaryParameterEstimates : Prop where
  baseChange12 : TowerCoverProperties
  hDiscPull : DiscPullbackStep
  limitStage : LoopPeriodStep
  periodStage : BoundaryPeriodStep
  connectionStage : ConnectionGaugeStep
  shrinkBound : ShrinkBoundStep
  limitBound : LimitBoundStep
  assembleStage : TowerBoundStep
  genusBound : RootControlStep
  levelData3 : TrivialMonodromyPunctureLift
  hLevelPair : PlaneLiftStep
  hEndpoint5 : CoveringLiftEndpointContinuity
  levelPair : ConvexLiftStep
  exportStage : ChartExportStep
  exportAux : AuxExportStep
  exportCombined : CombinedExportStep
  dualCombined : DualCombinedStep
  finalStage : FinalBoundStep

structure OrderedLevelConclusions : Prop where
  level : TowerCoverProperties
  discPullback : DiscAndPullbackCompatibility
  bound : TowerBoundFromMonodromy
  thetaEstimate : ConstancyFromRootControl
  spanning2 : EllipticObstructionFromCharts
  admissible6 : SectionsAbsorbedFromCharts
  levels2 : ConvexDomainLiftExists
  family : CoveringLiftEndpointContinuity

theorem ordered_levels_of_stages (additionLawsExistIff : BoxEstimates) (o : Order.AuxiliaryParameterEstimates) (hFirstInput4 : CommonChartDomainFacts) (hSecondInput4 : WeightedLocalPointwiseBound)
    (h : AuxiliaryParameterEstimates) : OrderedLevelConclusions := by
  have hOrderInput2 : Order.LocalTransportCoverExistence := o.hOrderInput2
  have sizeBound6 : Order.HolomorphicL2Lift := o.sizeBound6
  have logNormSq2 : Order.LogNormSqLaplacianIdentity := o.logNormSq2
  have combinedBound3 : Order.ProbabilityDerivativeBound := o.combinedBound3 sizeBound6 logNormSq2
  have growthBound6 : Order.SummableKernelAreaBound := o.growthBound6
  have growthCombined : Order.ProbabilityFormEstimates := o.growthCombined combinedBound3 growthBound6
  have massInput : Order.PuncturedDiskStokesFormula := o.massInput additionLawsExistIff
  have massAux : Order.LogGrowthFluxLowerBound := o.massAux
  have mass : Order.SubharmonicLaplacianIntegralBound := o.mass massInput massAux
  have derivedAux : Order.ArbitrarilySmallWeightedCircles := o.derivedAux
  have heightBound25 : Order.TotalPeriodBoundOfCurlBound := o.heightBound25 massInput mass derivedAux
  have vanishingFiber : Order.VanishingLocusFiberBound := o.vanishingFiber
  have partition : Order.TwiceDifferentiablePartitionOfUnity := o.partition
  have boxInput : Order.LocallyBoundedHolomorphicLimit := o.boxInput additionLawsExistIff
  have boxAux : Order.FiniteDimensionalL2PeakBound := o.boxAux
  have cellInput : Order.PrincipalCoverLocalSections := o.cellInput additionLawsExistIff
  have existsCoverBound : Order.WeightedFiberBoundFromCompactSet := o.existsCoverBound additionLawsExistIff
  have volumeGrowth : Order.FiniteDimensionalFiberPeakBound := o.volumeGrowth additionLawsExistIff boxAux
  have limit : Order.NonvanishingLimitCriterion := o.limit additionLawsExistIff cellInput boxInput
  have genericSequence : Order.NonzeroLiftsOnOpenSet := o.genericSequence additionLawsExistIff cellInput
  have cellStage : Order.CurveLiftedSectionFacts := o.cellStage additionLawsExistIff cellInput
  have shrinkStage : Order.FiniteExceptionalFibers := o.shrinkStage additionLawsExistIff cellStage sizeBound6 vanishingFiber
  have shrink : Order.FiniteFiberRemovalPreservesDegree := o.shrink additionLawsExistIff
  have gauge : Order.EquivariantPotentialExistence := o.gauge additionLawsExistIff cellStage growthCombined partition
  have connection : Order.ConnectionFromGauge := o.connection cellStage growthCombined
  have gaugeStage : Order.FiberTraceDifferentialEstimates := o.gaugeStage additionLawsExistIff cellStage
  have loopPeriod : Order.LoopPeriodErrorBound := o.loopPeriod additionLawsExistIff cellStage gaugeStage
  have dualInput3 : Order.BoundaryIntegralDecomposition := o.dualInput3
  have baseChange12 : TowerCoverProperties := h.baseChange12
  have hDiscPull : DiscAndPullbackCompatibility := h.hDiscPull additionLawsExistIff
  have limitStage : LoopMonodromyIntegralBound := h.limitStage additionLawsExistIff gaugeStage loopPeriod
  have periodStage : CuspMonodromySumBound := h.periodStage additionLawsExistIff gaugeStage dualInput3 limitStage
  have connectionStage : MonodromyDegreeBound := h.connectionStage additionLawsExistIff cellStage gauge connection gaugeStage heightBound25 periodStage
  have shrinkBound : DegreeDoublingBound := h.shrinkBound additionLawsExistIff shrinkStage shrink connectionStage
  have limitBound : DimensionGrowthGivesSection := h.limitBound additionLawsExistIff existsCoverBound volumeGrowth limit baseChange12
  have assembleStage : TowerBoundFromMonodromy := h.assembleStage additionLawsExistIff cellInput genericSequence baseChange12 hDiscPull shrinkBound limitBound
  have genusBound : ConstancyFromRootControl := h.genusBound additionLawsExistIff hDiscPull
  have levelData3 : TrivialMonodromyPunctureLift := h.levelData3
  have hLevelPair : ConvexDomainLiftExists := h.hLevelPair hOrderInput2 levelData3
  have hEndpoint5 : CoveringLiftEndpointContinuity := h.hEndpoint5
  have levelPair : MultivariableLiftExists := h.levelPair hLevelPair hEndpoint5
  have exportStage : MonomialCurveGrowth := h.exportStage additionLawsExistIff hDiscPull
  have exportAux : CurveGermFactorsThroughChart := h.exportAux additionLawsExistIff hDiscPull
  have exportCombined : LocalMonodromyConjugacy := h.exportCombined levelPair exportStage
  have dualCombined : EllipticObstructionFromCharts := h.dualCombined baseChange12 exportStage exportAux exportCombined
  have finalStage : SectionsAbsorbedFromCharts := h.finalStage additionLawsExistIff hFirstInput4 hSecondInput4 baseChange12 levelPair exportStage
  exact ⟨baseChange12, hDiscPull, assembleStage, genusBound, dualCombined, finalStage, hLevelPair, hEndpoint5⟩

end ArithmeticCore.MilnorWood2.OrderedLevels
