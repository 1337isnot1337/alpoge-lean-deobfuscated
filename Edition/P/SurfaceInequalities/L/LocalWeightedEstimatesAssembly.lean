/- Reading edition
Combines a determinant valuation lemma with block row determinant formulas and degree
substitution facts to derive the weighted local estimates from the quantitative local
inputs.
-/

import P.SurfaceInequalities.L.LocalDropMinorBoundAssembly
import P.SurfaceInequalities.L.LocalStatementFromQuantitativeInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem weighted_local_estimates_of_inputs : AuxiliaryInputs → WeightedLocalEstimates := fun T =>
have hPoleAux : ProductMinorDominates := det_mul_le_minor_of_bounded
  have hRelationFiberBound : DividedDifferenceMinorBound := block_row_det_formula2 T.val.pole hPoleAux
  have hDegreeSub : UnitSubobjectSupFamily := unit_subobject_sup_step T.point_bound_inputs.degreeSub
  have hSlopeAux : UnitMinorFromResidueIndependence := lift_of_residue_independence
  have hSlopeResult : DropBoundFromMinors := orthonormal_basis_assembly2 T.point_bound_inputs.degreeSub hDegreeSub hSlopeAux
  have avoid : FiniteHyperplaneAvoidance2 := linear_change_of_variables
  have hMatrixBounds : IntegralSectionProperties := base_fill_property T
  have ideal : BranchIdealProperties := local_branch_auxiliary T
  have mean : ExistsBranchEvaluationLift := fill_implies_step T ideal
  have hIdealAux : LocalScalarParameterDecomposition := division_step_of_scale_chain T ideal
  have hShiftDerivation : LocalDerivationBound := graph_subgroup_property T ideal
  have hShiftAux : DerivativeOrderControl := model_point_cover T
  have hShiftResult : WronskianOrderControl := filled_cover_property T hMatrixBounds ideal hShiftDerivation hShiftAux
  have hFourAux : BooleanVertexInterpolation := boolean_vertex_interpolation T
  have hPowLeAux : SingleVertexSectionExists := single_vertex_section_exists T
  have hPowerStep : NonvanishingSectionAtVertex := structure_from_generators T hFourAux hPowLeAux
  have hPowerResult2 : SectionInterpolationProperties := skeleton_assembly T hFourAux hPowLeAux hPowerStep
  have exact : IsAdmissibleZeta := shifted_vertex_product_bound T hMatrixBounds ideal mean hPowerResult2
  have hShortAux2 : SplitGadgetExists := skeleton_property T
  have hSkeleton : NextRefinementBranchTransfer := transfer_along_embedding T.loc.skel
  have hSkeletonResult : BoundedTangentFromGadget := reduction_step_bound T hSkeleton
  have short : IsShortOffDiagonal := family_reduction T hShortAux2 hSkeletonResult
  have hIdealMeanAux : GluedModelIdealTransfer := center_selection_property T ideal mean
  have hMatrixAux : GluedModelNonvanishing := center_data_property T
  have hMatrixResult : CongruenceSubspaceRealization := choose_centers_assembly T hMatrixBounds hIdealMeanAux hMatrixAux
  have hMatrixIdealAux : CertificateCoordinates := fiber_divisor_identity T hMatrixBounds ideal
  have hMatrixIdealResult : BranchParameterDecomposition := valuation_order_bound T hMatrixBounds ideal hIdealAux hMatrixIdealAux
  have combine : AuxiliaryResults := prescribed_order_section T avoid hMatrixBounds ideal hShiftResult hPowerResult2
  have pick : ExistsDegreeFifteenSectionPair := bounded_section_of_aux T hMatrixBounds hShiftResult combine
  have solve : ScaledLocalSpan := local_span_of_inputs T hMatrixBounds ideal hMatrixIdealResult
  have hSpanAux : SectionPairSpan := homogeneous_eval_bound T hMatrixBounds ideal
  have span : Span := span_of_inputs T hMatrixBounds ideal pick solve hSpanAux
  have hExactAux : CongruenceLiftToHigherWeight := final_local_bound_assembly T hMatrixBounds ideal mean exact
  have hDegreeMeanAux : WeightedTensorUnitBall := block_bound_from_log T hDegreeSub hMatrixBounds mean
  have hSlopeInput : BranchNormAgreement := char_zero_function_field_bound T
  have hFiberSlopeResult : DropBoundFromBranchNorms := routing_lower_bound_assembly T hRelationFiberBound hSlopeResult hDegreeMeanAux hSlopeInput
  have scale : InfiniteDepthScaling := local_scaling_estimate T hSlopeInput
  have colon : ScaledQuadraticMultiplierMembership := leading_space_description
  have wide : ApproxCongruenceDropBound := approx_congruence_drop_bound T hPowerResult2 hMatrixResult hFiberSlopeResult
  ⟨T.val.quartic, hSlopeInput, local_drop_minor_bound T hSlopeInput wide, combined_local_estimate T hPoleAux hMatrixBounds (area_mean_value_inequalities2 T hMatrixBounds ideal mean exact)
    short span hExactAux hSlopeInput scale colon wide⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
