/- Reading edition
Chains every intermediate implication of the local estimate, from minor bounds through
refined minor bounds, into a single implication producing the local estimate from the
quantitative inputs.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open ValuedFunctionFields

theorem local_results_of_inputs (h1 : ProductMinorStep) (h2 : BlockRowDetStep) (h3 : UnitSubobjectSupStep) (h4 : ResidueMinorStep) (h5 : DropBoundStep) (hAvoid12 : DiagonalFunctionalStep)
    (h7 : RationalLogTangentStep) (hBranchIdeal : BranchIdealStep) (hPreliminaries : PreliminariesStep) (hDivision4 : LocalDecompositionOfInputs) (hDerivativeIdeal : DerivativeIdealStep) (h12 : DerivativeOrderStep)
    (h13 : WronskianOrderStep) (hBooleanInterp : BooleanInterpolationStep) (hSingleVertex : SingleVertexStep) (hNonvanishingVertex : NonvanishingVertexStep) (hSectionExistence : SectionExistenceStep) (hAdmissibleZeta : AdmissibleZetaStep)
    (hSplitGadget : SplitGadgetStep) (hRefinementTransfer : RefinementTransferStep) (h21 : BoundedTangentStep) (hShortOffDiagonal : ShortOffDiagonalStep) (h23 : GluedIdealStep)
    (hGluedNonvanishing : GluedNonvanishingStep) (hCongruenceSubspace : CongruenceSubspaceStep) (hCertificate5 : CertificateStep) (hCurveNeighborhood : CurveNeighborhoodStep) (hPrescribedOrder : PrescribedOrderStep) (hAvoidHyperplanes : SectionPairExistenceOfInputs)
    (hRationalSolution : ScaledLocalSpanOfInputs) (h31 : SectionPairSpanStep) (h32 : SpanOfInputs) (hCongruenceLift : CongruenceLiftStep) (hApproxSubspace2 : ApproximateSubspaceStep) (hCombinedApprox : CombinedApproxStep)
    (hWeightedTensor : WeightedTensorStep) (hLengthSum : LengthSumStep) (hBranchNorm : BranchNormStep) (hBranchDrop : BranchDropStep) (hDepthScaling2 : InfiniteDepthScalingReduction)
    (hColon : LeadingSpaceStep) (h42 : LocalMinorStep) (hFinalStep12 : RefinedMinorStep) :
    AuxiliaryInputs → LocalData := fun T =>
  have hPoleInput : ProductMinorDominates := h1
  have hRelationFiber : DividedDifferenceMinorBound := h2 T.val.pole hPoleInput
  have hDegreeSub : UnitSubobjectSupFamily := h3 T.point_bound_inputs.degreeSub
  have hUnitMinor : UnitMinorFromResidueIndependence := h4
  have hDropBound : DropBoundFromMinors := h5 T.point_bound_inputs.degreeSub hDegreeSub hUnitMinor
  have avoid : FiniteHyperplaneAvoidance2 := hAvoid12
  have tangentBounds : IntegralSectionProperties := h7 T
  have ideal : BranchIdealProperties := hBranchIdeal T
  have mean : ExistsBranchEvaluationLift := hPreliminaries T ideal
  have meanData : LocalScalarParameterDecomposition := hDivision4 T ideal
  have shiftDerivation : LocalDerivationBound := hDerivativeIdeal T ideal
  have shiftSpec : DerivativeOrderControl := h12 T
  have shiftResult : WronskianOrderControl := h13 T tangentBounds ideal shiftDerivation shiftSpec
  have hFourAux : BooleanVertexInterpolation := hBooleanInterp T
  have hPowLeAux : SingleVertexSectionExists := hSingleVertex T
  have hPowResult : NonvanishingSectionAtVertex := hNonvanishingVertex T hFourAux hPowLeAux
  have liftedDerivations : SectionInterpolationProperties := hSectionExistence T hFourAux hPowLeAux hPowResult
  have exact : IsAdmissibleZeta := hAdmissibleZeta T tangentBounds ideal mean liftedDerivations
  have localData : SplitGadgetExists := hSplitGadget T
  have skelData : NextRefinementBranchTransfer := hRefinementTransfer T.loc.skel
  have skelResult : BoundedTangentFromGadget := h21 T skelData
  have short : IsShortOffDiagonal := hShortOffDiagonal T localData skelResult
  have meanBound : GluedModelIdealTransfer := h23 T ideal mean
  have auxData : GluedModelNonvanishing := hGluedNonvanishing T
  have auxResult : CongruenceSubspaceRealization := hCongruenceSubspace T tangentBounds meanBound auxData
  have idealData : CertificateCoordinates := hCertificate5 T tangentBounds ideal
  have idealResult : BranchParameterDecomposition := hCurveNeighborhood T tangentBounds ideal meanData idealData
  have combine : AuxiliaryResults := hPrescribedOrder T avoid tangentBounds ideal shiftResult liftedDerivations
  have pick : ExistsDegreeFifteenSectionPair := hAvoidHyperplanes T tangentBounds shiftResult combine
  have solve : ScaledLocalSpan := hRationalSolution T tangentBounds ideal idealResult
  have solveData : SectionPairSpan := h31 T tangentBounds ideal
  have span : Span := h32 T tangentBounds ideal pick solve solveData
  have choiceInput : CongruenceLiftToHigherWeight := hCongruenceLift T tangentBounds ideal mean exact
  have choose : ApproximateSubspaceRealization := hApproxSubspace2 T tangentBounds ideal mean liftedDerivations auxResult
  have hChoice4 : ApproximateQuadraticProductSpan := hCombinedApprox T tangentBounds short span choiceInput choose
  have lengthInput : WeightedTensorUnitBall := hWeightedTensor T hDegreeSub tangentBounds mean
  have length : LengthSumBound := hLengthSum T hPoleInput tangentBounds mean
  have finalAux : BranchNormAgreement := hBranchNorm T
  have finalResult : DropBoundFromBranchNorms := hBranchDrop T hRelationFiber hDropBound lengthInput finalAux
  have scale : InfiniteDepthScaling := hDepthScaling2 T finalAux
  have colon : ScaledQuadraticMultiplierMembership := hColon
  have hGrowthAux13 : LocalMinorBound := h42 T liftedDerivations finalAux finalResult
  have hScaleResult : RefinedLocalMinorBound := hFinalStep12 T tangentBounds hChoice4 length finalResult scale colon
  ⟨T.val.quartic, finalAux, hGrowthAux13, hScaleResult⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
