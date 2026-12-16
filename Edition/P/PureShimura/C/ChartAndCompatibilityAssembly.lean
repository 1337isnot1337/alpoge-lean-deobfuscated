/- Reading edition
Combines a long list of analytic, arithmetic, Lie-theoretic and modular hypotheses to
obtain both local chart existence and theta chart compatibility, then deduces genus
transfer data for every datum.
-/

import P.PureShimura.C.ContractibleTraceBalls
import P.PureShimura.I.IntertwinerBoundFromModularData
import P.PureShimura.R.RationalStructureOfDomainProjection
import P.PureShimura.G.GenericLiftViaIteratedDerivatives
import P.PureShimura.S.SpecialPointsTorusStabilizers
import P.PureShimura.C.ComplexifiedProjectionProperties
import P.PureShimura.S.SpanProjectionOfDomain
import P.PureShimura.B.BasepointSliceDimension
import P.PureShimura.A.AnalyticContinuationOfModularLifts
import P.PureShimura.G.GrowthMembershipAndWordReachability
import P.PureShimura.M.MatrixAnalyticDerivatives
import P.PureShimura.S.SiegelSetFinitenessAndGeneration
import P.PureShimura.C.CayleyCoordinatesAndAnalyticity
import P.PureShimura.D.DiscLiftingFromRationalConjugation
import P.PureShimura.L.LevelCompatibleRationalAutomorphisms
import P.PureShimura.L.LocalChartAnalyticity
import P.PureShimura.J.JetCorrespondenceAlgebra
import P.PureShimura.J.JetCorrespondenceGroupoid
import P.PureShimura.F.FinalBoundAssemblyStep
import P.PureShimura.A.AnalyticFactorsAndRelationClosure
import P.PureShimura.T.ThresholdObstructionExclusion
import P.PureShimura.I.IteratedVectorFieldDerivativeBounds
import P.PureShimura.M.ModularDescentOfCorrespondences
import P.PureShimura.Z.ZariskiSpanNormalization
import P.PureShimura.V.ValuationLowerBoundAssembly
import P.PureShimura.M.ModularAlgebraicityOfSlashes
import P.PureShimura.C.ConeSystemTransportAlongCorrespondences
import P.PureShimura.C.ConeEquationsAndChartLifts
import P.PureShimura.G.GaloisLimitConvergence
import P.PureShimura.G.GaloisDatumUniqueness
import P.PureShimura.C.ChartVectorFieldCalculus
import P.PureShimura.Q.QuantitativeInverseFunctions
import P.PureShimura.I.InjectivityOfPowersCongruentToOne
import P.PureShimura.L.LimitFixedSubfields
import P.PureShimura.C.ComplexAutomorphismsAndTranscendence
import P.PureShimura.K.KillingDualReconstruction
import P.PureShimura.T.ThetaChartGaloisCompatibility
set_option autoImplicit false
namespace PureShimura2.scaleFactor5

theorem charts_and_compatibility_of_hypotheses (_ : Siegel2.F.domainAutomorphismProperties) (_ : Siegel2.F.GaloisTransitivity) (_ : Siegel2.F.hMulBound6) (_ : Siegel2.F.AdjointPairs) (_ : Siegel2.WeightedSlTwoNormEstimate) (_ : Siegel2.ReducedBoundProperties) (_ : Siegel2.TraceBoundedConjugatesInSet) (_ : Lie.Comparison2) (_ : Lie.PeriodDomainCompatibility)
    (_ : N.BoundedFrobeniusPrime) (_ : N.domainAutomorphismProperties) (_ : N.AdaptedValuationEstimates) (_ : F.CanonicalHeights2) (_ : F.SpecialLieStructure) (_ : F.MinimalLieDomainProperties) (_ : F.SpecialPointCountabilityAndDensity) (_ : F.hTwoLeC) (_ : F.LocalFinitenessAndTranslateLifting) (_ : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (_ : EntrywiseAnalyticAt.automorphicFormsClosure)
    (_ : EntrywiseAnalyticAt.existsEquivariantMatrixForm) (_ : EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.ThetaBaseWithDivisibleWeight) (_ : FunctionalTranscendence.PeriodCoordinateTopology) (_ : FunctionalTranscendence.DefiningMatrixHeightBound) (_ : HasLocalProductExpansion.ComponentBoundsTransfer) (_ : HasLocalProductExpansion.AutomorphicClosedSetCriterion) (_ : HasLocalProductExpansion.WeakSpecialTranscendenceBound) (_ : AdaptedPolynomialBasis) (_ : ThetaBaseExistence) (_ : PrimeFiltrationFamily)
    (_ : ThetaAlgebraicityFromTorsion) : LocalChartsExist ∧ ChartThetaCompatibility := by
  have : powerSumNonvanishing := by apply PureShimura2.scaleFactor5.PowerInjectivity.pow <;> assumption
  have : ApproximatingTranslateExists := by apply PureShimura2.scaleFactor5.LimitFixedSubfields.controlled_approx_of_same_point <;> assumption
  have : IntertwinerEntryBound := by apply PureShimura2.scaleFactor5.IntertwinerBoundFromModularData.standardProductBasis <;> assumption
  have : JetCorrespondenceRingLaws := by apply PureShimura2.scaleFactor5.JetCorrespondenceAlgebra.jet_correspondence_ring_laws <;> assumption
  have : AlgebraicDerivativeBounds := by apply PureShimura2.scaleFactor5.LocalLiftData.twistedKillingForm <;> assumption
  have : LocalChartsExist := by apply PureShimura2.scaleFactor5.Ab.local_charts_exist_of_realization <;> assumption
  have : ChartAnalyticityLaws := by apply PureShimura2.scaleFactor5.Ab.eq_zero_of_eventually_zero_convex <;> assumption
  have : valuationModelCriterion := by apply PureShimura2.scaleFactor5.ChartVectorFieldCalculus.valuation_criterion_of_bound <;> assumption
  have : torsionLevelFromThreeBounds := by apply PureShimura2.scaleFactor5.ChartVectorFieldCalculus.hcLe2 <;> assumption
  have : ConjugationDataLaws := by apply PureShimura2.scaleFactor5.ChartVectorFieldCalculus.conjugation_data_laws_hold <;> assumption
  have : AlgebraicIdempotentExists := by apply PureShimura2.scaleFactor5.SpanProjection.algebraicIdempotentExists_of_approximatingTranslate <;> assumption
  have : CompactProjectionLaws := by apply PureShimura2.scaleFactor5.SpanProjection.flip_conjugate_holds <;> assumption
  have : CommutationCriterion := by apply PureShimura2.scaleFactor5.CayleyChart.perm_apply_eq_of_fixes_torsion <;> assumption
  have : FinitelyGeneratedOfDegree2 := by apply PureShimura2.scaleFactor5.SiegelSetFinitenessAndGeneration.finitely_generated_of_assembly <;> assumption
  have : SpecialPointStructure2 := by apply PureShimura2.scaleFactor5.SpecialPointStructure.special_point_properties_hold <;> assumption
  have : TraceBallsContractibleAndCovering := by apply PureShimura2.scaleFactor5.ContractibleTraceBalls.trace_balls_contractible_covering <;> assumption
  have : TraceBallProperties := by apply PureShimura2.scaleFactor5.ContractibleTraceBalls.domain_property_of_invariance <;> assumption
  have : RationalProjection2.spanCondition := by apply PureShimura2.scaleFactor5.RationalProjection2.rowSchedule <;> assumption
  have : IsogenyImageLevelCompatibility := by apply PureShimura2.scaleFactor5.RationalProjection2.mul_eq_smul_one_of_reverse <;> assumption
  have : ModularAlgebraicityLaws := by apply PureShimura2.scaleFactor5.K.reduction_step2 <;> assumption
  have : AdaptedProfileScheme := by apply PureShimura2.scaleFactor5.S.rankStructure <;> assumption
  have : ValuationLowerBound2 := by apply PureShimura2.scaleFactor5.S.valuation_lower_bound_proof <;> assumption
  have : BoundedGenericLift2 := by apply PureShimura2.scaleFactor5.LocalLiftData.bounded_generic_lift_holds <;> assumption
  have : factorization3 := by apply PureShimura2.scaleFactor5.MatrixAnalyticDerivatives.parameterFiber <;> assumption
  have : ModelTransitionBounds := by apply PureShimura2.scaleFactor5.S.exists_bounded_algebraic_lift <;> assumption
  have : LocalImmersionStatement := by apply PureShimura2.scaleFactor5.S.etaOfScale <;> assumption
  have : PolyGrowthCongruentIsUnipotent := by apply PureShimura2.scaleFactor5.Ab.unique_up_to_congruence <;> assumption
  have : ContinuationAlongContractible := by apply PureShimura2.scaleFactor5.Ab.final_theorem_of_inputs <;> assumption
  have : existsGoodWronskianScalar := by apply PureShimura2.scaleFactor5.S.lam <;> assumption
  have : LocallyUniformPropagation := by apply PureShimura2.scaleFactor5.QuantitativeInverseFunctions.tendsto_of_uniform_on_preconnected <;> assumption
  have : InjectiveLimitStability := by apply PureShimura2.scaleFactor5.QuantitativeInverseFunctions.eventually_injective_of_uniform_limit <;> assumption
  have : TraceAlgebraExtension := by apply PureShimura2.scaleFactor5.ThresholdObstructionExclusion.no_obstruction_beyond_threshold <;> assumption
  have : LiftingStatement3 := by apply PureShimura2.scaleFactor5.ProjectionAlgebra.mem_intertwiner_iff <;> assumption
  have : CocycleCorrection := by apply PureShimura2.scaleFactor5.ProjectionLimits.arg <;> assumption
  have : frameTransportUnderBasisChange := by apply PureShimura2.scaleFactor5.GaloisLimitConvergence.trace_mul_neg <;> assumption
  have : LocalGaloisDeformation := by apply PureShimura2.scaleFactor5.Transport4.preserves_pairing_of_additivity <;> assumption
  have : ThetaAnalyticContinuation2 := by apply PureShimura2.scaleFactor5.AnalyticContinuation.exists_mask_index_congr_one2 <;> assumption
  have : GlobalGaloisDeformation := by apply PureShimura2.scaleFactor5.AnalyticContinuation.truncatedExp <;> assumption
  have : GaloisEquivThetaRatios := by apply PureShimura2.scaleFactor5.K.norm2 <;> assumption
  have : EventualGaloisConjugates := by apply PureShimura2.scaleFactor5.ModularDescentOfCorrespondences.descent_from_finite_generation <;> assumption
  have : compatibleLevelsExist := by apply PureShimura2.scaleFactor5.GaloisAutomorphisms.group_compatibility_of_lifts <;> assumption
  have : AlgebraicFieldOfDefinition := by apply PureShimura2.scaleFactor5.ModularDescentOfCorrespondences.final_assembly_theorem <;> assumption
  have : discLiftingCriterion := by apply PureShimura2.scaleFactor5.DominatesLogIterates.hGlb <;> assumption
  have : LevelTransport := by apply PureShimura2.scaleFactor5.DominatesLogIterates.hkBound6 <;> assumption
  have : extendLie := by apply PureShimura2.scaleFactor5.KillingDualReconstruction.main_assembly6 <;> assumption
  exact ⟨‹_›, by apply ChartAssembly.chart_theta_compatibility_holds <;> assumption⟩

theorem main_of_inputs4 (h : LocalChartsExist ∧ ChartThetaCompatibility) : GenusTransferExists ∧ Nonempty Scheme2 :=
  ⟨ChartAssembly.canon2 h.1 h.2, ⟨⟨fun D => (ChartAssembly.canon2 h.1 h.2 D).some⟩⟩⟩

end PureShimura2.scaleFactor5
