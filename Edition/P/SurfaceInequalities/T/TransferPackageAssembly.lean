/- Reading edition
Combines all the individual implication steps for derivations, frames, independence,
places, canonical divisors, dimensions and residue sums into the full bundle of
ultraproduct transfer statements under the standing hypotheses.
-/

import P.SurfaceInequalities.U.UltraproductTransferInterface

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers

open ValuedFunctionFields

theorem box_estimates_of_reductions (h1 : ChainRuleReduction) (h2 : FrameLiftingOfChainRule) (h3 : IndependenceReduction) (h4 : PlaceLimitStep) (h5 : SpanTransferStep) (hDegreeTheoryStep : DegreeTheoryOfInputs)
    (h7 : UnramifiedLiftStep) (hKernelLocal : PlaceSpecializationReduction) (hCanonVanishing : CanonicalVanishingStep) (hCanonTransfer : CanonicalTransferStep) (hDimension : DimensionStep) (h12 : PrimalityReduction) (h13 : CoverTransferOfCanonicalDivisor)
    (hPlaceSum3 : PlaceSumStep) (hRemoveAux : PairingTransferReduction) (hFiberCover : UltraproductFieldInput) (hExistsDescent : ExistsDescentStep) (hTensorExt2 : BaseChangeReduction) :
    FunctionFieldInputs → GluingAndGenusBound.FrameDifferentOrder → Val.BoxEstimates → BoxEstimates := fun c d v =>
  have deriv' : EventualChainRule := h1 c
  have hFrames2 : EventualFrameLifting := h2 c deriv'
  have indep' : Indep := h3 c deriv' hFrames2
  have hDegreeAux14 : PlaceLimitDichotomy := h4 c
  have hCanonAux : EventualSpanOverAdjoin := h5
  have hFramesData : SumComponentDegrees := hDegreeTheoryStep c hFrames2 indep' hDegreeAux14 hCanonAux
  have hKernelAux3 : UniqueUnramifiedPlaceAbove := h7 c hDegreeAux14 hFramesData
  have hDegreeStep : PlaceSpecializationExistence := hKernelLocal c hDegreeAux14 hKernelAux3
  have hInertia3 : CanonicalOrderZeroCriterion := hCanonVanishing c d
  have canon' : IsCanonicalDivisor := hCanonTransfer c deriv' hCanonAux hInertia3
  have dim' : SectionSpaceDimensionBounds := hDimension c
  have hIndepCanon : Approximation3 := h12 c indep' canon' dim'
  have hPathAux2 : CoverAndZetaTransfer := h13 c canon'
  have hBounds8 : Bounds6 := hPlaceSum3 c
  have hTraceBound : EventualPairingCompatibility := hRemoveAux v.pairing6 v.traceForm hIndepCanon hPathAux2 hBounds8
  have product' : UltraproductFieldExistence := hFiberCover
  have exists' : Exists := hExistsDescent c product'
  have hCombined : FunctionFieldBaseChange2 := hTensorExt2 c
  ⟨deriv', hFrames2, hFramesData, hDegreeStep, canon', dim', hIndepCanon, hPathAux2, hBounds8, hTraceBound, exists', hCombined⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers
