/- Reading edition
Bundles twelve intermediate statements into a scaled level estimate package and derives
it, together with the final inequality, from the scheme inputs and place axioms.
-/

import P.SurfaceInequalities.M.MainInequalityFromReductions
import P.SurfaceInequalities.A.AdaptedBasisOverLocalRing
import P.SurfaceInequalities.D.DerivationQuotientReductionProof
import P.SurfaceInequalities.N.NonSmoothSpecialFiberPoints
import P.SurfaceInequalities.M.ModelDataReductionViaAdaptedBases
import P.SurfaceInequalities.I.IntegralityTowardClosedReduction
import P.SurfaceInequalities.M.MinimalPrimeOverRadicalPrincipal
import P.SurfaceInequalities.C.CommonDenominatorForDerivations
import P.SurfaceInequalities.N.NumberFieldValuationSubringsAreDvr
import P.SurfaceInequalities.F.FiniteEmbeddingsLinearDependence
import P.SurfaceInequalities.S.SchemeInputsFinalAssembly
import P.SurfaceInequalities.P.PullbackModelPointCharacterization
import P.SurfaceInequalities.G.GaloisActionOnPushoutField
import P.SurfaceInequalities.S.SmoothModelsAreReduced
import P.SurfaceInequalities.S.ScaledPeriodsCompletionBound
import P.SurfaceInequalities.T.TraceMassBoundsAtComplexPoints
import P.SurfaceInequalities.U.UnitTraceViaDerivations
import P.SurfaceInequalities.L.LogChartReductionProof
import P.SurfaceInequalities.A.AffineChartSectionsOverValuationRing
import P.SurfaceInequalities.H.HeightBaseChangeAndGaloisLifting
import P.SurfaceInequalities.V.ValuationExtensionThroughGaloisClosure
import P.SurfaceInequalities.P.ParameterChangeReductionProof
import P.SurfaceInequalities.P.PluriformDimensionViaGaloisInvariance
import P.SurfaceInequalities.P.PlaceOrdersAndPluriformTransfer
import P.SurfaceInequalities.T.TranscendentalPluriformReduction
import P.SurfaceInequalities.S.SmoothPrimeDerivationInput
import P.SurfaceInequalities.A.AdaptedIntegralityViaValuations
import P.SurfaceInequalities.D.DerivationUniquenessAndTowerEstimates

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

structure ApproximationConditions : Prop where
  schemeData2 : TranscendentalDerivationPluriforms
  schemeComparison : MassBoundGivesUnitTrace
  isGalois2 : GaloisDescentProperties
  varietyData : PluriformMembershipTransfer
  varietyBounds : PluriformSpaceDimensions
  valuationExtension : ValuationExtensionExists2
  schemeExtension : PluriformParameterChange
  towerInput3 : PlanePresentationHeightModel
  expTower : ExistsCompatibleCommonFrame
  toImportedCharts : EtaleAtlasExistence
  chartData6 : LocalChartsGiveModelData
  good_reduction_has_model : GoodReductionHasModel

theorem rounding_balance_identity (k : SchemeInputs) (c : ValuedFunctionFields.FunctionFieldInputs) : ApproximationConditions :=
  have hPrelim : NumberFieldValuationRingProperties := dvr_finite_residue
  have hField : DerivationQuotientInValuation := derivation_quotient_reduction_proof k
  have hFieldAux : SmoothPrimeHasDerivation := smooth_prime_has_derivation_proof k
  have hDerivData : BoundedPointsLinearDependence := linear_dependence_proof
  have hStateDeriv : UniformCoordinateDenominator := extension_height_bound_proof k hPrelim
  have hBaseData : SectionLatticeExistence := scaled_periods_of_completion_bounds hPrelim hStateDeriv
  have hClosureData2 : ExistsInvertibleMatrixWithTailRows := adapted_basis_exists
  have hClosureState : ExistsValuationAtMinimalPrime := minimal_prime_valuation
  have hRelativeHeightBounds2 : Closed2 := surjectivity_to_closed_reduction_proof hPrelim hClosureState
  have hHeightAux : GenericFiberIdentification := pullback_model_points
  have hHeightResult : AffineChartIntegralityModel := affine_chart_reduction_proof k
  have hCombined : SmoothChartsGiveLogCharts := log_chart_reduction_proof k hPrelim hField hFieldAux hHeightAux hHeightResult
  have hCombinedAux : EtaleAtlasExistence := height_to_pair_bound_step4 k hPrelim hDerivData hCombined
  have hCurveRes : GoodReductionHasModel := good_reduction_model_reduction_proof k hPrelim
  have hTwoVarAux : TranscendentalDerivationPluriforms := transcendental_pluriform_reduction_proof k
  have hTwoVariety : GaloisDescentProperties := frame_descent_reduction_proof k
  have hVarietyParams : PluriformMembershipTransfer := pluriform_transfer_reduction_proof c k
  have hVarietyReduction : PluriformSpaceDimensions := pluriform_dimension_reduction_proof c hTwoVariety hVarietyParams
  have hVarietyAux : ValuationExtensionExists2 := valuation_extension_proof
  have hVarietyState : AdaptedBasisLocalIntegrality := adapted_integrality_reduction_proof hPrelim hClosureState hTwoVariety hVarietyAux
  have hFinal : LocalChartsGiveModelData := model_data_reduction_proof hPrelim hBaseData hClosureData2 hRelativeHeightBounds2 hVarietyReduction hVarietyState
  have hKLemma : TraceIntegralMassBound := trace_mass_reduction_proof k
  have hParamsData : MassBoundGivesUnitTrace := unit_trace_reduction_proof c k hKLemma
  have hTwoVarImage : PlanePresentationHeightModel := plane_model_reduction_proof hTwoVariety
  have hKResult : PluriformParameterChange := parameter_change_reduction_proof k
  have hParamResult : ExistsCompatibleCommonFrame := tower_estimate_reduction_proof c k
  ⟨hTwoVarAux, hParamsData, hTwoVariety, hVarietyParams, hVarietyReduction, hVarietyAux, hKResult,
    hTwoVarImage, hParamResult, hCombinedAux, hFinal, hCurveRes⟩

theorem done : SchemeInputs → ValuedFunctionFields.FunctionFieldInputs → (∀ g, 2 ≤ g → SmoothCurveData.UniformPlanePresentationBound g) → UniformPlaneHeightEstimate → UniformCurveHeightEstimate :=
  curve_height_bound_of_plane_height_bound dvr_finite_residue derivation_quotient_reduction_proof smooth_prime_has_derivation_proof linear_dependence_proof extension_height_bound_proof scaled_periods_of_completion_bounds adapted_basis_exists minimal_prime_valuation surjectivity_to_closed_reduction_proof pullback_model_points
    affine_chart_reduction_proof log_chart_reduction_proof height_to_pair_bound_step4 good_reduction_model_reduction_proof transcendental_pluriform_reduction_proof frame_descent_reduction_proof pluriform_transfer_reduction_proof pluriform_dimension_reduction_proof valuation_extension_proof adapted_integrality_reduction_proof model_data_reduction_proof trace_mass_reduction_proof
    unit_trace_reduction_proof plane_model_reduction_proof parameter_change_reduction_proof tower_estimate_reduction_proof scheme_inputs_assembly

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
