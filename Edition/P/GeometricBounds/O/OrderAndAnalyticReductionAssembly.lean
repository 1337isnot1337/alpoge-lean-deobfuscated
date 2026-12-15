/- Reading edition
Organizes the implications among ordered group constructions, holomorphic estimates, and
covering arguments, then combines them to derive the final lifting reduction from box
estimates.
-/

import P.GeometricBounds.C.ConfigurationCoversAndPeriodBounds

namespace ArithmeticCore.MilnorWood2.Order

def OrderedKernelFromPlanarBound : Prop := PolygonIsoperimetricInequality → OrderedShiftKernelExistence

def ConjugationKernelFromOrder : Prop := OrderedShiftKernelExistence → ConjugationShiftKernelExistence

def WordWeightPropertiesFromNormalForm : Prop := UniqueNormalization → ReducedWordWeightProperties

def CofinalityFromWordCalculus : Prop := UniqueNormalization → ReducedWordWeightProperties → FullWordPowerCofinality

def CofinalWeightFromWordCalculus : Prop := UniqueNormalization → ReducedWordWeightProperties → FullWordPowerCofinality → ReducedWordCofinalWeight

def AdjacentInvarianceFromWords : Prop := UniqueNormalization → ReducedWordWeightProperties → AdjacentLiftPreservesWeight

def PermutationLiftsFromAdjacentLifts : Prop := AdjacentSwapLiftProperties → AdjacentLiftPreservesWeight → AdjacentInversionInduction → CompatiblePermutationLifts

def ResidualSequenceFromNormalForm : Prop := UniqueNormalization → AutomorphismResidualSequence

def PermutationLiftSystemAssembly : Prop := ConjugationShiftKernelExistence → ReducedWordCofinalWeight → SubsetWordProperties → CompatiblePermutationLifts → AutomorphismResidualSequence → PermutationLiftSystemExistence

def ProbabilityBoundFromLogNorm : Prop := HolomorphicL2Lift → LogNormSqLaplacianIdentity → ProbabilityDerivativeBound

def ProbabilityFormsFromAreaBound : Prop := ProbabilityDerivativeBound → SummableKernelAreaBound → ProbabilityFormEstimates

def StokesFromBoxEstimates : Prop := BoxEstimates → PuncturedDiskStokesFormula

def LaplacianMassFromStokesAndFlux : Prop := PuncturedDiskStokesFormula → LogGrowthFluxLowerBound → SubharmonicLaplacianIntegralBound

def PlaneBoundFromMassAndStokes : Prop := PuncturedDiskStokesFormula → SubharmonicLaplacianIntegralBound → ArbitrarilySmallWeightedCircles → TotalPeriodBoundOfCurlBound

def HolomorphicLimitFromBoxEstimates : Prop := BoxEstimates → LocallyBoundedHolomorphicLimit

def ConfigurationCoverSystemFromInputs : Prop := PermutationLiftSystemExistence → LocalTransportCoverExistence → SeparatedSubsetTransport → ConfigurationCoverSystemExistence

def PrincipalCoverSectionsFromBoxEstimates : Prop := BoxEstimates → PrincipalCoverLocalSections

def FiberBoundFromBoxEstimates : Prop := BoxEstimates → WeightedFiberBoundFromCompactSet

def FiberPeakBoundFromL2PeakBound : Prop := BoxEstimates → FiniteDimensionalL2PeakBound → FiniteDimensionalFiberPeakBound

def ArithmeticFoundationsFromHolomorphicLimits : Prop := BoxEstimates → PrincipalCoverLocalSections → LocallyBoundedHolomorphicLimit → NonvanishingLimitCriterion

def WeightedSectionExistenceFromInputs : Prop := BoxEstimates → ConfigurationCoverPullbacks → WeightedFiberBoundFromCompactSet → FiniteDimensionalFiberPeakBound → NonvanishingLimitCriterion → WeightedSectionExistenceOfDimensionGrowth

def OpenNonzeroLiftsFromLocalSections : Prop := BoxEstimates → PrincipalCoverLocalSections → NonzeroLiftsOnOpenSet

def CurveSectionsFromLocalSections : Prop := BoxEstimates → PrincipalCoverLocalSections → CurveLiftedSectionFacts

def ExceptionalFibersFromZeroBound : Prop := BoxEstimates → CurveLiftedSectionFacts → HolomorphicL2Lift → VanishingLocusFiberBound → FiniteExceptionalFibers

def FiniteFiberRemovalFromBoxEstimates : Prop := BoxEstimates → FiniteFiberRemovalPreservesDegree

def EquivariantPotentialFromInputs : Prop := BoxEstimates → CurveLiftedSectionFacts → ProbabilityFormEstimates → TwiceDifferentiablePartitionOfUnity → EquivariantPotentialExistence

def ConnectionFromProbabilityForms : Prop := CurveLiftedSectionFacts → ProbabilityFormEstimates → ConnectionFromGauge

def TraceEstimatesFromCurveSections : Prop := BoxEstimates → CurveLiftedSectionFacts → FiberTraceDifferentialEstimates

def LoopBoundFromTraceEstimates : Prop := BoxEstimates → CurveLiftedSectionFacts → FiberTraceDifferentialEstimates → LoopPeriodErrorBound

def BoundaryPeriodsFromLoopBounds : Prop := BoxEstimates → FiberTraceDifferentialEstimates → LoopPeriodErrorBound → BoundaryIntegralDecomposition → MonodromyCircleIntegralErrorBound

def TotalShiftFromPlaneBound : Prop := BoxEstimates → CurveLiftedSectionFacts → EquivariantPotentialExistence → ConnectionFromGauge → FiberTraceDifferentialEstimates → MonodromyCircleIntegralErrorBound → TotalPeriodBoundOfCurlBound → TotalMonodromyShiftBound

def EnergyDegreeBoundFromMonodromy : Prop := BoxEstimates → MeromorphicMonodromyShift → FiniteExceptionalFibers → FiniteFiberRemovalPreservesDegree → TotalMonodromyShiftBound → EnergyDegreeBound

def CoverCriterionFromCurveBound : Prop := BoxEstimates → ConfigurationCoverPullbacks → PrincipalCoverLocalSections → WeightedSectionExistenceOfDimensionGrowth → NonzeroLiftsOnOpenSet → EnergyDegreeBound → ConfigurationCoverFamilyCriterion

def SimpleRootTowerLiftFromBoxEstimates : Prop := BoxEstimates → ExistsRecursiveGeneration

structure AuxiliaryParameterEstimates : Prop where
  initialInput2 : PolygonIsoperimetricInequality
  inputData : OrderedKernelFromPlanarBound
  derivedInput : ConjugationKernelFromOrder
  normalForm : UniqueNormalization
  branch : WordWeightPropertiesFromNormalForm
  normalBranch : CofinalityFromWordCalculus
  branchData : CofinalWeightFromWordCalculus
  baseCondition4 : SubsetWordProperties
  hOrderBase2 : AdjacentSwapLiftProperties
  branchSpec : AdjacentInvarianceFromWords
  hOrderStep : AdjacentInversionInduction
  intermediateCondition : PermutationLiftsFromAdjacentLifts
  residual : ResidualSequenceFromNormalForm
  residualReduction : PermutationLiftSystemAssembly
  hOrderInput2 : LocalTransportCoverExistence
  sizeBound6 : HolomorphicL2Lift
  logNormSq2 : LogNormSqLaplacianIdentity
  combinedBound3 : ProbabilityBoundFromLogNorm
  growthBound6 : SummableKernelAreaBound
  growthCombined : ProbabilityFormsFromAreaBound
  massInput : StokesFromBoxEstimates
  massAux : LogGrowthFluxLowerBound
  mass : LaplacianMassFromStokesAndFlux
  derivedAux : ArbitrarilySmallWeightedCircles
  heightBound25 : PlaneBoundFromMassAndStokes
  vanishingFiber : VanishingLocusFiberBound
  partition : TwiceDifferentiablePartitionOfUnity
  boxInput : HolomorphicLimitFromBoxEstimates
  boxAux : FiniteDimensionalL2PeakBound
  terminalInput : SeparatedSubsetTransport
  initialStage : ConfigurationCoverSystemFromInputs
  initialData5 : MeromorphicMonodromyShift
  additionInput : ConfigurationCoverPullbacks
  cellInput : PrincipalCoverSectionsFromBoxEstimates
  existsCoverBound : FiberBoundFromBoxEstimates
  volumeGrowth : FiberPeakBoundFromL2PeakBound
  limit : ArithmeticFoundationsFromHolomorphicLimits
  arithmeticStep : WeightedSectionExistenceFromInputs
  genericSequence : OpenNonzeroLiftsFromLocalSections
  cellStage : CurveSectionsFromLocalSections
  shrinkStage : ExceptionalFibersFromZeroBound
  shrink : FiniteFiberRemovalFromBoxEstimates
  gauge : EquivariantPotentialFromInputs
  connection : ConnectionFromProbabilityForms
  gaugeStage : TraceEstimatesFromCurveSections
  loopPeriod : LoopBoundFromTraceEstimates
  dualInput3 : BoundaryIntegralDecomposition
  period : BoundaryPeriodsFromLoopBounds
  periodReduction : TotalShiftFromPlaneBound
  parameterBound5 : EnergyDegreeBoundFromMonodromy
  parameterReduction : CoverCriterionFromCurveBound

theorem lift_reduction_of_ingredients (h : AuxiliaryParameterEstimates) : SimpleRootTowerLiftFromBoxEstimates := fun input => by
  have initialInput2 : PolygonIsoperimetricInequality := h.initialInput2
  have inputData : OrderedShiftKernelExistence := h.inputData initialInput2
  have derivedInput : ConjugationShiftKernelExistence := h.derivedInput inputData
  have normalForm : UniqueNormalization := h.normalForm
  have branch : ReducedWordWeightProperties := h.branch normalForm
  have normalBranch : FullWordPowerCofinality := h.normalBranch normalForm branch
  have branchData : ReducedWordCofinalWeight := h.branchData normalForm branch normalBranch
  have baseCondition4 : SubsetWordProperties := h.baseCondition4
  have hOrderBase2 : AdjacentSwapLiftProperties := h.hOrderBase2
  have branchSpec : AdjacentLiftPreservesWeight := h.branchSpec normalForm branch
  have hOrderStep : AdjacentInversionInduction := h.hOrderStep
  have intermediateCondition : CompatiblePermutationLifts := h.intermediateCondition hOrderBase2 branchSpec hOrderStep
  have residual : AutomorphismResidualSequence := h.residual normalForm
  have residualReduction : PermutationLiftSystemExistence := h.residualReduction derivedInput branchData baseCondition4 intermediateCondition residual
  have hOrderInput2 : LocalTransportCoverExistence := h.hOrderInput2
  have sizeBound6 : HolomorphicL2Lift := h.sizeBound6
  have logNormSq2 : LogNormSqLaplacianIdentity := h.logNormSq2
  have combinedBound3 : ProbabilityDerivativeBound := h.combinedBound3 sizeBound6 logNormSq2
  have growthBound6 : SummableKernelAreaBound := h.growthBound6
  have growthCombined : ProbabilityFormEstimates := h.growthCombined combinedBound3 growthBound6
  have massInput : PuncturedDiskStokesFormula := h.massInput input
  have massAux : LogGrowthFluxLowerBound := h.massAux
  have mass : SubharmonicLaplacianIntegralBound := h.mass massInput massAux
  have derivedAux : ArbitrarilySmallWeightedCircles := h.derivedAux
  have heightBound25 : TotalPeriodBoundOfCurlBound := h.heightBound25 massInput mass derivedAux
  have vanishingFiber : VanishingLocusFiberBound := h.vanishingFiber
  have partition : TwiceDifferentiablePartitionOfUnity := h.partition
  have boxInput : LocallyBoundedHolomorphicLimit := h.boxInput input
  have boxAux : FiniteDimensionalL2PeakBound := h.boxAux
  have terminalInput : SeparatedSubsetTransport := h.terminalInput
  have initialStage : ConfigurationCoverSystemExistence := h.initialStage residualReduction hOrderInput2 terminalInput
  have initialData5 : MeromorphicMonodromyShift := h.initialData5
  have additionInput : ConfigurationCoverPullbacks := h.additionInput
  have cellInput : PrincipalCoverLocalSections := h.cellInput input
  have existsCoverBound : WeightedFiberBoundFromCompactSet := h.existsCoverBound input
  have volumeGrowth : FiniteDimensionalFiberPeakBound := h.volumeGrowth input boxAux
  have limit : NonvanishingLimitCriterion := h.limit input cellInput boxInput
  have arithmeticStep : WeightedSectionExistenceOfDimensionGrowth := h.arithmeticStep input additionInput existsCoverBound volumeGrowth limit
  have genericSequence : NonzeroLiftsOnOpenSet := h.genericSequence input cellInput
  have cellStage : CurveLiftedSectionFacts := h.cellStage input cellInput
  have shrinkStage : FiniteExceptionalFibers := h.shrinkStage input cellStage sizeBound6 vanishingFiber
  have shrink : FiniteFiberRemovalPreservesDegree := h.shrink input
  have gauge : EquivariantPotentialExistence := h.gauge input cellStage growthCombined partition
  have connection : ConnectionFromGauge := h.connection cellStage growthCombined
  have gaugeStage : FiberTraceDifferentialEstimates := h.gaugeStage input cellStage
  have loopPeriod : LoopPeriodErrorBound := h.loopPeriod input cellStage gaugeStage
  have dualInput3 : BoundaryIntegralDecomposition := h.dualInput3
  have period : MonodromyCircleIntegralErrorBound := h.period input gaugeStage loopPeriod dualInput3
  have periodReduction : TotalMonodromyShiftBound := h.periodReduction input cellStage gauge connection gaugeStage period heightBound25
  have parameterBound5 : EnergyDegreeBound := h.parameterBound5 input initialData5 shrinkStage shrink periodReduction
  have parameterReduction : ConfigurationCoverFamilyCriterion := h.parameterReduction input additionInput cellInput arithmeticStep genericSequence parameterBound5
  exact fun d => (initialStage d).elim fun A => ⟨A.F, parameterReduction d A⟩

end ArithmeticCore.MilnorWood2.Order
