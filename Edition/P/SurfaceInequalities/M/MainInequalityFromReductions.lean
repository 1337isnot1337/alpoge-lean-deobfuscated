/- Reading edition
States the master assembly that derives the main height inequality from the scheme inputs,
place axioms, uniform plane bounds and preperiodic bounds, given every reduction
statement.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

theorem curve_height_bound_of_plane_height_bound (hStateInput : DvrFiniteResidueStatement) (hFieldInput5 : DerivationQuotientReduction) (hFieldAuxInput : SmoothPrimeReduction)
    (hChartInput3 : LinearDependenceStatement) (hPeriodDataInput : CoordinateDenominatorOfInputs) (hScalePeriods : ScaledPeriodsOfCompletionBounds) (hAdaptedBasisInput : AdaptedBasisStatement)
    (hClosureInput2 : MinimalPrimeValuationStatement) (hPlane2 : ClosedOfValuationInputs) (hAffineUnit : ModelPointsStatement) (hHeightAuxInput : AffineChartReduction)
    (hChartBoundsInput : LogChartReduction) (hConstruction6 : EtaleAtlasExistenceOfInputs) (hStateAuxInput : GoodReductionModelReduction) (hFieldDataInput : TranscendentalPluriformReduction)
    (hTwoVarietyInput : FrameDescentReduction) (hVarietyParamsInput : PluriformTransferReduction) (hVarietyReductionInput : PluriformDimensionReduction) (hVarietyAuxInput : ValuationExtensionStatement)
    (hVarietyClosureInput : AdaptedIntegralityReduction) (hPeriodReductionInput : ModelDataReduction) (hTowerBaseInput : TraceMassReduction) (hTowerDataInput : UnitTraceReduction)
    (hTwoVarietyAuxInput : PlaneModelReduction3) (hTowerAuxInput : ParameterChangeReduction) (hTowerEstimate : CompatibleCommonFrameOfInputs) (hSchemeInputs : SchemeInputsAssembly) :
    SchemeInputs → ValuedFunctionFields.FunctionFieldInputs → (∀ g, 2 ≤ g → SmoothCurveData.UniformPlanePresentationBound g) → UniformPlaneHeightEstimate → UniformCurveHeightEstimate := fun k c sp fb =>
  have hBase : NumberFieldValuationRingProperties := hStateInput
  have hField : DerivationQuotientInValuation := hFieldInput5 k
  have hFieldAux : SmoothPrimeHasDerivation := hFieldAuxInput k
  have hCore : BoundedPointsLinearDependence := hChartInput3
  have hFrame : UniformCoordinateDenominator := hPeriodDataInput k hBase
  have hDerived : SectionLatticeExistence := hScalePeriods hBase hFrame
  have hDerivedAux : ExistsInvertibleMatrixWithTailRows := hAdaptedBasisInput
  have hClosureData : ExistsValuationAtMinimalPrime := hClosureInput2
  have hClosureStep : Closed2 := hPlane2 hBase hClosureData
  have hRelativeHeightBounds : GenericFiberIdentification := hAffineUnit
  have hHeightAux : AffineChartIntegralityModel := hHeightAuxInput k
  have hCombined : SmoothChartsGiveLogCharts := hChartBoundsInput k hBase hField hFieldAux hRelativeHeightBounds hHeightAux
  have hFinal : EtaleAtlasExistence := hConstruction6 k hBase hCore hCombined
  have hLocalAux : GoodReductionHasModel := hStateAuxInput k hBase
  have hGlobalAux : TranscendentalDerivationPluriforms := hFieldDataInput k
  have hTwoVariety : GaloisDescentProperties := hTwoVarietyInput k
  have hReductionAux : PluriformMembershipTransfer := hVarietyParamsInput c k
  have hVarietyReduction : PluriformSpaceDimensions := hVarietyReductionInput c hTwoVariety hReductionAux
  have hReductionStep : ValuationExtensionExists2 := hVarietyAuxInput
  have hReductionFinal : AdaptedBasisLocalIntegrality := hVarietyClosureInput hBase hClosureData hTwoVariety hReductionStep
  have hAssembled : LocalChartsGiveModelData := hPeriodReductionInput hBase hDerived hDerivedAux hClosureStep hVarietyReduction hReductionFinal
  have hInputAux : TraceIntegralMassBound := hTowerBaseInput k
  have hInputBound : MassBoundGivesUnitTrace := hTowerDataInput c k hInputAux
  have hSecondAux : PlanePresentationHeightModel := hTwoVarietyAuxInput hTwoVariety
  have hThirdAux : PluriformParameterChange := hTowerAuxInput k
  have hFinalAux : ExistsCompatibleCommonFrame := hTowerEstimate c k
  hSchemeInputs k hFinal hLocalAux hGlobalAux hTwoVariety hVarietyReduction hAssembled hInputBound hSecondAux hThirdAux hFinalAux sp fb

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
