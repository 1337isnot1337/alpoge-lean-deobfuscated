/- Reading edition
Combines coordinate laws, limit estimates, degree transfer laws, and fourteen auxiliary
hypotheses to establish the full collection of independence and level lifting laws.
-/

import P.Arithmetic.B.BoundedFiberReductionStatements

namespace ArithmeticCore.E.HasBoundedFibers
open ArithmeticCore.E.DegreeCompatible

theorem assemble_independent_renaming_laws (hV : wittCoordinateLaws) (hW : limitEstimateLaws) (hR : DegreeTransferLaws)
    (base_input_of_v_w : IndepRenameReduction)
    (left_input_of_v_w : IndepDisplacementReduction)
    (right_input_of_v_w : DisjointMoveReduction)
    (combine_inputs_of_v_w_r : LevelStepLiftingReduction)
    (direct_consequence_of_v_w : AuxiliaryLimitReduction)
    (hPatchRelation : LevelStepConsequenceReduction)
    (pair_input_of_v_w : IndependentApproximationReduction)
    (hPatchPair : InverseActionTransferReduction)
    (joint_input_of_v_w_r : NearFixedTransformReduction)
    (joint_aux_of_v_w_r : NearFixedPairReduction)
    (left_aux_of_v_w : NearFixedSmulReduction)
    (right_aux_of_v_w : NearFixedOfDistReduction)
    (base_aux_of_v_w : NearFixedMonoReduction)
    (near_fixed_comp_of_laws : NearFixedCompReduction) : IndependentRenamingLaws := by
  have hBaseInput : IndepRename := base_input_of_v_w hV hW
  have hLeftInput : IndepDisplacement := left_input_of_v_w hV hW
  have hRightInput : DisjointMove := right_input_of_v_w hV hW
  have hCombinedInput : LevelStepLifting2 := combine_inputs_of_v_w_r hV hW hR hBaseInput hLeftInput hRightInput
  have hPairInput2 : LevelIndexMono := direct_consequence_of_v_w hV hW
  have hCombinedConsequence : IteratedLevelLifting := hPatchRelation hV hW hR hCombinedInput
  have hPairAux : IndependentApproximation := pair_input_of_v_w hV hW
  have hPairCondition : InverseActionTransfer := hPatchPair hV hW
  have hTripleInput : NearFixedTransform := joint_input_of_v_w_r hV hW hR
  have hTripleAux : NearFixedPair := joint_aux_of_v_w_r hV hW hR
  have hPairProperty : NearFixedOfApproxSmul := left_aux_of_v_w hV hW
  have hPairRequirement : NearFixedOfApproxDist := right_aux_of_v_w hV hW
  have hPairConclusion : NearFixedOfApproxMono := base_aux_of_v_w hV hW
  have hNearFixedComp : NearFixedOfApproxLipschitzComp := near_fixed_comp_of_laws hV hW
  exact ⟨hBaseInput, hLeftInput, hRightInput, hCombinedInput, hCombinedConsequence, hPairInput2, hPairAux,
      hPairCondition, hTripleInput,
    hTripleAux, hPairProperty, hPairRequirement, hPairConclusion, hNearFixedComp⟩

end ArithmeticCore.E.HasBoundedFibers
