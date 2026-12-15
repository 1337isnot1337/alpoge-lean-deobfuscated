/- Reading edition
Packages each monodromy step as an implication from a bundle of imported inputs and
earlier steps, then combines all steps to derive the full collection of conclusions about
projections, closedness and monodromy data.
-/

import P.GeometricBounds.M.MilnorWoodStepStatements

namespace ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
open Order Monodromy

structure MonodromyInputs : Prop where
  normalForm : UniqueNormalization
  branch : ReducedWordWeightProperties
  branchData : ReducedWordCofinalWeight
  inputData : OrderedShiftKernelExistence
  hOrderBase2 : AdjacentSwapLiftProperties
  hOrderStep : AdjacentInversionInduction
  hNormal2 : wordActionLaws
  hNormalConsequence : ConjugacyGroupoidLaws
  hBranchStep : adjacentSwapCompatibility
  chain : OrbitWeightDichotomy
  hChain8 : adaptedPowerSeparation
  leastData : coxeterTraceLengthLaws
  hBranchChain2 : colorTwistMonotonicity
  hNormalStep : fixedSubgroupResidualSeparation

def ProjectionStep : Prop := MonodromyInputs → ProjectionSectionCompatible

def HolonomyStep : Prop := MonodromyInputs → FixedPointTrivialHolonomy

def ClosedLiftStep : Prop := MonodromyInputs → ProjectionSectionCompatible → FixedPointTrivialHolonomy → ClosedLiftsToExtension

def TwoLoopsStep : Prop := MonodromyInputs → TwoLoopsNotClosed

def DescentStep : Prop := MonodromyInputs → ProjectionSectionCompatible → NonAdaptedDescends

def AdaptedExistenceStep : Prop := MonodromyInputs → ExistsAdaptedOfNotClosed

def ColorTwistStep : Prop := MonodromyInputs → ExistsAdaptedOfNotClosed → ColorTwistFixedImpliesClosed

def AffineCompatStep : Prop := MonodromyInputs → GoodApproxAffineCompatible

def CocycleStep : Prop := MonodromyInputs → ExistsInvariantShiftCocycle

def MonodromyDataStep : Prop := MonodromyInputs → ExistsAdaptedOfNotClosed → ExistsInvariantShiftCocycle → MonodromyDataNonempty

structure AuxiliaryParameterEstimates : Prop where
  erase : ProjectionStep
  cm_totally_imaginary : HolonomyStep
  cm_real_subfield : ClosedLiftStep
  cm_degree_two : TwoLoopsStep
  cm_conj_central : DescentStep
  cm_unit_index : AdaptedExistenceStep
  cm_class_number : ColorTwistStep
  cm_regulator : AffineCompatStep
  cm_discriminant : CocycleStep
  cm_main : MonodromyDataStep

structure StepConclusions : Prop where
  erase : ProjectionSectionCompatible
  cm_real_subfield : ClosedLiftsToExtension
  cm_degree_two : TwoLoopsNotClosed
  cm_conj_central : NonAdaptedDescends
  cm_class_number : ColorTwistFixedImpliesClosed
  cm_regulator : GoodApproxAffineCompatible
  cm_main : MonodromyDataNonempty

theorem AuxiliaryParameterEstimates.top (h : AuxiliaryParameterEstimates) (cmFieldPropertiesProof : MonodromyInputs) : StepConclusions := by
  have erase : ProjectionSectionCompatible := h.erase cmFieldPropertiesProof
  have cm_totally_imaginary : FixedPointTrivialHolonomy := h.cm_totally_imaginary cmFieldPropertiesProof
  have cm_real_subfield : ClosedLiftsToExtension := h.cm_real_subfield cmFieldPropertiesProof erase cm_totally_imaginary
  have cm_degree_two : TwoLoopsNotClosed := h.cm_degree_two cmFieldPropertiesProof
  have cm_conj_central : NonAdaptedDescends := h.cm_conj_central cmFieldPropertiesProof erase
  have cm_unit_index : ExistsAdaptedOfNotClosed := h.cm_unit_index cmFieldPropertiesProof
  have cm_class_number : ColorTwistFixedImpliesClosed := h.cm_class_number cmFieldPropertiesProof cm_unit_index
  have cm_regulator : GoodApproxAffineCompatible := h.cm_regulator cmFieldPropertiesProof
  have cm_discriminant : ExistsInvariantShiftCocycle := h.cm_discriminant cmFieldPropertiesProof
  have cm_main : MonodromyDataNonempty := h.cm_main cmFieldPropertiesProof cm_unit_index cm_discriminant
  exact ⟨erase, cm_real_subfield, cm_degree_two, cm_conj_central, cm_class_number, cm_regulator, cm_main⟩

end ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
