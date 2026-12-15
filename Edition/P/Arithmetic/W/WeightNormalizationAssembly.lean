/- Reading edition
Combines the interpolation, gluing, specialization, base change, Wronskian, orthonormality
and gauge steps, among others, to obtain weight normalization and restriction, and
submultiplicative weight norms when imported models are cofinite.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements

namespace ArithmeticCore.ValuedFunctionFields.Statements3

theorem weight_normalization_and_main_reduction (h1 : InterpolationStep) (h2 : GluedDimensionStep) (h3 : GluedConsequenceStep) (h4 : SpecializationStep) (h5 : LocalDataApproximationReduction) (hTwistMono : SectionFamilyReduction)
    (h7 : GeneratorTwistStep) (hConjInput : GaussSupStep) (hGraphInput2 : ReductionLandsStep) (hRationalPhase2 : PrimalityReduction) (hGraphConj : InterpolationDataStep) (h12 : FrameAutomorphismStep)
    (h13 : QuantitativeMatrixDescentReduction2) (hSaturated8 : WronskianCriterionReduction) (hGaussSum : GenericUnitStep) (hTwistStep : EventualOrthonormalStep) (hNuInput : SubmultiplicativeStep) (hGaugeMass : GaugeFromMassInput)
    (hBoundStep2 : FixedOrthonormalStep) (hFinalStep10 : HatNormStep) (h21 : HatNormConclusionStep) (G : GlobalGeometryInputs) (K : LocalModelInputs) :
    MainInputs2 ∧ (ImportedModelsCofinite → MainResults) :=
  have ev := h1 G.saturated_of_lift_base
  have hSkelApp := h2 G.saturated_of_lift_base K.skel ev
  have rr := h3 G.saturated_of_lift_base K.skel hSkelApp
  have re := h4 G K
  have hAux := h7 G K
  have cn := hConjInput G K hAux
  have hCombined := hRationalPhase2 G K re cn (hGraphInput2 G K hAux) rr
  have mv := h12 G.saturated_of_lift_base
  ⟨⟨hCombined.1, rr, hCombined.2, hGraphConj G K hAux cn, ev, hSkelApp, re, hTwistMono G K hSkelApp re (h5 G K), hAux, cn, mv⟩, fun N =>
    have nu := hNuInput G K N cn
    have hb := hBoundStep2 G mv (h13 G.degreeSub) nu hGaugeMass
    h21 G mv (h13 G.degreeSub) (hTwistStep G K N cn (hSaturated8 G.saturated_of_lift_base) (hGaussSum G K.gaussSum)) nu hGaugeMass hb (hFinalStep10 G mv nu hb)⟩

end ArithmeticCore.ValuedFunctionFields.Statements3
