/- Reading edition
Packages geometric and valuation hypotheses and combines auxiliary results to establish
boundedness of degree sets and a conditional local weight inequality.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open TangentFrame

structure ArithmeticPrerequisites : Prop where
  saturated_of_lift_base : ValuedFunctionFields.FunctionFieldInputs
  val : Val.BoxEstimates
  valuation2 : Val.IntegralityFromGaussBound
  place : PlaceProperties
  valuationData3 : FrameFacts
  branchEstimate : DeterminantEvaluationBound
  rat : RationalityFacts
  scheme_inputs_hold : Scheme.SchemeInputs
  change : SmoothCurveData.CurveBaseChangeProperties2
  schemeData2 : Scheme.TranscendentalDerivationPluriforms
  schemeComparison : Scheme.MassBoundGivesUnitTrace
  isGalois2 : Scheme.GaloisDescentProperties
  varietyData : Scheme.PluriformMembershipTransfer
  varietyBounds : Scheme.PluriformSpaceDimensions
  valuationExtension : Scheme.ValuationExtensionExists2
  schemeExtension : Scheme.PluriformParameterChange
  towerInput3 : Scheme.PlanePresentationHeightModel
  expTower : Scheme.ExistsCompatibleCommonFrame
  toImportedCharts : Scheme.EtaleAtlasExistence
  chartData6 : Scheme.LocalChartsGiveModelData
  good_reduction_has_model : Scheme.GoodReductionHasModel

theorem joint_bounds_of_arithmetic_prerequisites (hGridPointStep : ExtendedGridPointOfBoxEstimates) (hEstimatesInput : DetNormalizationStep) (hAuxInput11 : ProgressionInterpolationStep) (hValTransfer : BranchTaylorBoundStep)
    (hDeriveValEstimate : NonarchIntegralityStep) (hSaturatedStep : ResidueDegreesOfPrerequisites) (hConvexComboInput : NearestPointEstimate) (hCombine6 : ArchimedeanPointwiseStep)
    (hReductionInput5 : AnnularIntegralEstimate) (hReduce8 : ArchimedeanMassStep) (hFiniteFieldInput : FiniteFieldModelStep) (hPlaceInput : BranchSeparationStep)
    (hGridEstimateInput : PlaceNormalizationStep) (hEvalDetBound : ValuationGradientStep) (hRationalInput : SectionPairExistsStep) (hSchemeAuxInput : EmbeddingMassBaseChangeStep)
    (hSchemeTransfer : TraceIntegralBoundStep) (hGlobalVolume2 : GlobalVolumeStep) (hTranslation4 : VolumeBoundEquivalenceOfSchemeInputs) (hBaseAuxInput : PlanePresentationStep2)
    (hBase2 : BaseOfSchemeInputs) (hChartTransfer : GoodSplitStep) (hDifferentialInput2 : BaseChangeOfSchemeAndPlaceFacts) (hFrameHeight : FrameHeightStep)
    (hMainReduction : DegreeBoundsStep) (hCurveReduction : LocalWeightBoundStep) :
    ArithmeticPrerequisites → DegreeBoundsNonemptyAndBoundedBelow ∧ ((∀ g, 2 ≤ g → SmoothCurveData.UniformPlanePresentationBound g) → RelativeVolumeBound → DegreeDifferenceLocalWeightBound) := fun g =>
  have hExtendedGridPoint : ExtendedGridPoint := hGridPointStep g.saturated_of_lift_base g.val
  have hEstimates4 : Estimates9 := hEstimatesInput
  have hAuxData4 : ProgressionInterpolationBound := hAuxInput11
  have hTransferred2 : BranchTaylorCoeffBounds := hValTransfer g.saturated_of_lift_base g.val g.valuationData3.eq hAuxData4
  have hValEstimate : NonarchIntegralityNearBranch := hDeriveValEstimate g.val g.valuation2 hTransferred2
  have hPullback7 : LocalCharacterization := hSaturatedStep g.saturated_of_lift_base g.val
  have hConvexCombo : ComplexNearestPointEstimate := hConvexComboInput
  have hCombined12 : ArchimedeanPointwiseBound := hCombine6 g.val hTransferred2 hPullback7 hConvexCombo
  have hReductionData3 : ComplexAnnularIntegralBound := hReductionInput5
  have hReduced10 : ArchimedeanMassBound := hReduce8 g.val hCombined12 hReductionData3
  have hFiniteFieldModel2 : FiniteSetDefinedOverExtension := hFiniteFieldInput
  have hPlaceData : BranchSeparationHeightBound := hPlaceInput g.place
  have hGridEstimate : PlaceNormalizedBasesExist := hGridEstimateInput g.saturated_of_lift_base g.valuationData3.eq hExtendedGridPoint hEstimates4
  have hGradientBound : VolumeUpperBound := hEvalDetBound g.place hValEstimate hReduced10 hFiniteFieldModel2 hPlaceData hGridEstimate
  have hRationalData : SectionPairDataExists := hRationalInput g.saturated_of_lift_base g.rat
  have hSchemeAux : EmbeddingMassBaseChange := hSchemeAuxInput g.scheme_inputs_hold
  have hSchemeResult : MassImpliesTraceIntegralBound := hSchemeTransfer g.saturated_of_lift_base g.scheme_inputs_hold g.schemeData2 g.schemeComparison hSchemeAux
  have hIterate5 : GlobalVolumeInequality := hGlobalVolume2 g.saturated_of_lift_base g.place g.valuationData3 g.branchEstimate hExtendedGridPoint hSchemeResult
  have hVarietyResult : CurveFrameVolumeBoundEquivalence :=
    hTranslation4 g.saturated_of_lift_base g.place g.scheme_inputs_hold g.schemeData2 g.isGalois2 g.varietyData g.varietyBounds g.valuationExtension g.schemeExtension hSchemeAux
  have hBaseAux6 : PlanePresentationExists := hBaseAuxInput g.scheme_inputs_hold
  have hBaseResult2 : Base := hBase2 g.scheme_inputs_hold g.schemeData2 g.isGalois2 g.varietyBounds g.towerInput3 g.expTower
  have hChartResult : GoodModelGivesGoodSplit := hChartTransfer g.saturated_of_lift_base g.scheme_inputs_hold g.schemeData2 g.toImportedCharts g.chartData6
  have hDifferentialExtension : PresentationPreservedUnderBaseChange := hDifferentialInput2 g.scheme_inputs_hold g.place
  have hDualResult : FrameHeightBounds := hFrameHeight g.change g.place hGradientBound hVarietyResult hDifferentialExtension
  have hMainResult2 : DegreeBoundsNonemptyAndBoundedBelow :=
    hMainReduction g.saturated_of_lift_base g.change g.place hGradientBound hRationalData hIterate5 hVarietyResult hBaseAux6 hBaseResult2 hDifferentialExtension
  ⟨hMainResult2, hCurveReduction g.place g.good_reduction_has_model hSchemeResult hVarietyResult hBaseResult2 hChartResult hDifferentialExtension hDualResult
    hMainResult2⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
