/- Reading edition
Organizes implications between word actions, compatibility, cycle counts, twists and order
kernels, then combines them with order hypotheses to derive the monodromy conclusions.
-/

import P.GeometricBounds.M.MonodromyActionsAndOrderData

namespace ArithmeticCore.MilnorWood2.Monodromy
open Order

def normalFormImpliesWordAction : Prop := UniqueNormalization → wordActionLaws

def GroupoidLawsFromWalk : Prop := wordActionLaws → ConjugacyGroupoidLaws

def adjacentWeightImpliesPairChange : Prop := UniqueNormalization → ReducedWordWeightProperties → AdjacentLiftPreservesWeight → wordActionLaws → adjacentPairWeightChange

def pairChangeImpliesSwapCompatibility : Prop := UniqueNormalization → ReducedWordWeightProperties → AdjacentSwapLiftProperties → wordActionLaws → adjacentPairWeightChange → adjacentSwapCompatibility

def swapsImplyLiftCompatibility : Prop := AdjacentSwapLiftProperties → AdjacentInversionInduction → wordActionLaws → ConjugacyGroupoidLaws → adjacentSwapCompatibility → permutationLiftCompatibility

def wordLawsImpliesLeastDefect : Prop := UniqueNormalization → ReducedWordWeightProperties → wordActionLaws → StepWeightPositivity

def OrbitDichotomyReduction : Prop := UniqueNormalization → ReducedWordWeightProperties → ReducedWordCofinalWeight → wordActionLaws → StepWeightPositivity → OrbitWeightDichotomy

def chainImpliesPowerSeparation : Prop := ReducedWordCofinalWeight → wordActionLaws → OrbitWeightDichotomy → adaptedPowerSeparation

def leastDefectImpliesTraceLengths : Prop := UniqueNormalization → ReducedWordWeightProperties → wordActionLaws → StepWeightPositivity → coxeterTraceLengthLaws

def traceLengthsImpliesCycleCriterion : Prop := UniqueNormalization → ReducedWordWeightProperties → wordActionLaws → OrbitWeightDichotomy → coxeterTraceLengthLaws → cycleCountClosedIff

def chainImpliesClosedColorsFixed : Prop := wordActionLaws → ConjugacyGroupoidLaws → OrbitWeightDichotomy → closedColorsImplyFixed

def traceLengthsImpliesColorDichotomy : Prop := UniqueNormalization → ReducedWordWeightProperties → wordActionLaws → OrbitWeightDichotomy → coxeterTraceLengthLaws → Invariant2

def chainImpliesAdaptedExistence : Prop := wordActionLaws → OrbitWeightDichotomy → existsAdaptedOfNotClosed

def chainImpliesTwistMonotonicity : Prop := UniqueNormalization → ReducedWordWeightProperties → ReducedWordCofinalWeight → wordActionLaws → OrbitWeightDichotomy → colorTwistMonotonicity

def twistMonotonicityImpliesClosure : Prop := ReducedWordCofinalWeight → wordActionLaws → adaptedPowerSeparation → existsAdaptedOfNotClosed → colorTwistMonotonicity → MonotoneColoringPeriodicity

def chainImpliesInvariantKernel : Prop := OrderedShiftKernelExistence → ReducedWordCofinalWeight → wordActionLaws → ConjugacyGroupoidLaws → OrbitWeightDichotomy → invariantShiftKernelExistence

def wordLawsImpliesResidualSeparation : Prop := UniqueNormalization → wordActionLaws → ConjugacyGroupoidLaws → fixedSubgroupResidualSeparation

def kernelAndResidualImpliesGroupData : Prop := ReducedWordCofinalWeight → wordActionLaws → ConjugacyGroupoidLaws → OrbitWeightDichotomy → existsAdaptedOfNotClosed → invariantShiftKernelExistence → fixedSubgroupResidualSeparation → monodromyGroupDataExistence

structure AuxiliaryParameterEstimates : Prop where
  hNormal2 : normalFormImpliesWordAction
  hNormalConsequence : GroupoidLawsFromWalk
  hBranch3 : adjacentWeightImpliesPairChange
  hBranchStep : pairChangeImpliesSwapCompatibility
  leastInput : swapsImplyLiftCompatibility
  least : wordLawsImpliesLeastDefect
  chain : OrbitDichotomyReduction
  hChain8 : chainImpliesPowerSeparation
  leastData : leastDefectImpliesTraceLengths
  boundaryData : traceLengthsImpliesCycleCriterion
  chainData : chainImpliesClosedColorsFixed
  fix : traceLengthsImpliesColorDichotomy
  chainSpec : chainImpliesAdaptedExistence
  hBranchChain2 : chainImpliesTwistMonotonicity
  twist : twistMonotonicityImpliesClosure
  derivedChain : chainImpliesInvariantKernel
  hNormalStep : wordLawsImpliesResidualSeparation
  combinedChain : kernelAndResidualImpliesGroupData

structure MonodromyConclusions : Prop where
  walkTrace : wordActionLaws
  carry : ConjugacyGroupoidLaws
  lift : permutationLiftCompatibility
  boundaryData : cycleCountClosedIff
  flat : closedColorsImplyFixed
  fix : Invariant2
  twist : MonotoneColoringPeriodicity
  group : monodromyGroupDataExistence

theorem assemble_monodromy_conclusions (o : Order.AuxiliaryParameterEstimates) (h : AuxiliaryParameterEstimates) : MonodromyConclusions := by
  have normalForm := o.normalForm
  have branch := o.branch normalForm
  have branchData := o.branchData normalForm branch (o.normalBranch normalForm branch)
  have branchSpec := o.branchSpec normalForm branch
  have hOrderBase2 := o.hOrderBase2
  have hOrderStep := o.hOrderStep
  have inputData := o.inputData o.initialInput2
  have hNormal2 : wordActionLaws := h.hNormal2 normalForm
  have hNormalConsequence : ConjugacyGroupoidLaws := h.hNormalConsequence hNormal2
  have hBranch3 : adjacentPairWeightChange := h.hBranch3 normalForm branch branchSpec hNormal2
  have hBranchStep : adjacentSwapCompatibility := h.hBranchStep normalForm branch hOrderBase2 hNormal2 hBranch3
  have leastInput : permutationLiftCompatibility := h.leastInput hOrderBase2 hOrderStep hNormal2 hNormalConsequence hBranchStep
  have least : StepWeightPositivity := h.least normalForm branch hNormal2
  have chain : OrbitWeightDichotomy := h.chain normalForm branch branchData hNormal2 least
  have hChain8 : adaptedPowerSeparation := h.hChain8 branchData hNormal2 chain
  have leastData : coxeterTraceLengthLaws := h.leastData normalForm branch hNormal2 least
  have boundaryData : cycleCountClosedIff := h.boundaryData normalForm branch hNormal2 chain leastData
  have chainData : closedColorsImplyFixed := h.chainData hNormal2 hNormalConsequence chain
  have fix : Invariant2 := h.fix normalForm branch hNormal2 chain leastData
  have chainSpec : existsAdaptedOfNotClosed := h.chainSpec hNormal2 chain
  have hBranchChain2 : colorTwistMonotonicity := h.hBranchChain2 normalForm branch branchData hNormal2 chain
  have twist : MonotoneColoringPeriodicity := h.twist branchData hNormal2 hChain8 chainSpec hBranchChain2
  have derivedChain : invariantShiftKernelExistence := h.derivedChain inputData branchData hNormal2 hNormalConsequence chain
  have hNormalStep : fixedSubgroupResidualSeparation := h.hNormalStep normalForm hNormal2 hNormalConsequence
  have combinedChain : monodromyGroupDataExistence := h.combinedChain branchData hNormal2 hNormalConsequence chain chainSpec derivedChain hNormalStep
  exact ⟨hNormal2, hNormalConsequence, leastInput, boundaryData, chainData, fix, twist, combinedChain⟩

end ArithmeticCore.MilnorWood2.Monodromy
