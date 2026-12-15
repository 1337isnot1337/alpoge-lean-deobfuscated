/- Reading edition
Combines all the reduction statements for minors, closure rules, integrality, heights,
regular functions and totals with the background hypotheses to assemble the full structure
of box estimates.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

open ValuedFunctionFields

theorem box_estimates_of_reductions2 (h1 : minorPropertiesStatement) (h2 : NormComparisonOfWeightedMinors) (h3 : cramerDualNormReduction) (h4 : SpanOfWeightedMinors) (h5 : algebraicRulesStatement) (depthInput : supSizeRulesStatement)
    (h7 : ratioRulesStatement) (logRatioRules : logRatioRulesStatement) (matrixRules : matrixRulesStatement) (polyStep : valuationExtensionReduction) (integralInput3 : ufdNonintegralValuationStatement) (h12 : IntegralReduction)
    (h13 : UniformCoordinateBoundsInput) (compareStep : FrameHeightStep) (algebraicInput : ScalarPowerDominationInput) (heightsStep : heightsReduction) (algMapImpl : AlgebraicMapImplication) (areaMeanStep : areaMeanReduction)
    (regularFns : PowerDominationReduction) (auxStep3 : productFormulaTotalsReduction) (h21 : FirstMomentLowerBoundReduction) (finalInput3 : denominatorClearingReduction) (h23 : CommonDenominatorStep) :
    NormMeanDegreeAxioms → GluingAndGenusBound.AlgebraicValuationExtension → Val.BoxEstimates → TangentFrame.PlaceProperties → CurveModuli.Dual → BoxEstimates := fun a e v p d =>
  have exists_coords_with_norm_bound : WeightedMinorProperties := h1
  have hSecondCond2 : NormComparisonAndNormalization := h2 exists_coords_with_norm_bound
  have hThirdCond : cramerDualNormStatement := h3 exists_coords_with_norm_bound
  have span : Span := h4 exists_coords_with_norm_bound
  have hGrowthInput3 : AlgebraicClosureRules := h5
  have hDepthLower3 : supSizeStatement := depthInput
  have hDepthConsequence : RatioClosureRules := h7 hDepthLower3
  have hAuxEstimate10 : LogRatioClosureRules := logRatioRules hDepthLower3 hDepthConsequence
  have hGrowthEstimate4 : matrixHeightRatioRules := matrixRules hGrowthInput3 hDepthConsequence
  have hPolyAux5 : valuationExtensionStatement2 := polyStep e v.normalizedCoordinate2 v.poly
  have hIntegralInput2 : nonintegralValuationStatement := integralInput3
  have hIntegral32 : Integral := h12 hPolyAux5 hIntegralInput2
  have bound' : IntegralityCriterion := h13
  have compare' : FrameHeightBounds := compareStep hDepthLower3 hIntegral32 bound'
  have hHeightInput5 : ExistsScalarPowerDomination := algebraicInput
  have hHeights : EffectiveMixedShimuraModelForm := heightsStep p hDepthLower3 compare'
  have hHeightConsequence : AlgebraicMapHeightBound := algMapImpl p hHeightInput5 hHeights
  have hSectionInput2 : FiniteStepsAndLogSupMoment := areaMeanStep a hDepthLower3
  have sections' : PowerDominationOfHeightBounds := regularFns a d hDepthLower3 hSectionInput2
  have hSectionAux2 : Auxiliary10 := auxStep3 p
  have transfer_integral_places : LowerBoundOfNonnegativeFirstMoment := h21 a hHeights hSectionInput2 sections' hSectionAux2
  have hFinalInput6 : denominatorClearingStatement := finalInput3 p
  have hResult : CommonDenominatorBound2 := h23 p hDepthLower3 hHeightConsequence hFinalInput6
  ⟨exists_coords_with_norm_bound, hSecondCond2, hThirdCond, span, hGrowthInput3, hDepthConsequence, hAuxEstimate10, hGrowthEstimate4, hHeightConsequence, hSectionInput2, hSectionAux2, transfer_integral_places, hResult⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
