/- Reading edition
Combines a large bundle of imported analytic, Lie and modular inputs to establish
level-indexed framework properties inductively and derive the main conclusions at
sufficiently large levels.
-/

import P.SpecialSubvarieties.Z.ZilberPinkLevelProperties
import P.Shimura.L.LabelledProductModelCriteria
import P.Shimura.M.MixedCoordinateModelAssembly
import P.MixedShimura.L.LevelSaturatedSlicesMixedModels
import P.Shimura.S.SliceGrowthAssemblyStatements
import P.Shimura.K.KappaCurveTranscendence
import P.Shimura.L.LabelledCurveCriterion
import P.Shimura.M.MixedModelSchemeSpecialization
import P.Shimura.M.MixedModelSchemeConjugation
import P.Shimura.B.BranchConsequenceForMixedModels
import P.Shimura.K.KappaAtypicalAssembly
import P.Shimura.T.ThetaPeriodLatticeAssembly
import P.Shimura.M.MixedCoordinateModelAssemblyPart2
import P.Shimura.L.LabelledCountingReduction
import P.MixedShimura.L.LevelwiseBoundsFromPackages

set_option autoImplicit false
namespace MixedCoordinateModels
open PureShimura2 MixedShimura3
structure modularRelationBound : Prop where
  (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (st : Siegel2.ModularAndThetaFormPowerComparison) (hSum8 : Siegel2.AnalyticUniformization.hLambdaBounds) (hMem8 : Siegel2.AnalyticUniformization.ThetaModerateGrowth) (analyticFrameCoordinates : HermitianTransfer.AnalyticFrameCoordinates) (en : MixedShimura2.AnalyticUniformization.LieEnvelopeDimensionCondition) (indexEmbed : A.Gate) (anchor : LocalUniformization.AnalyticUniformizationInputs)
  (product_chart_input : LocalChartFamilyExists) (heights_statement_holds : FormCharacterization) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (routing_lower_bound : SpecialLocalParametrization) (exists_singleton_norm_lower_bound : AnalyticCountableUnionCriterion) (locUnif : ProjectionDimensionBound) (local_finiteness_of_translates : LocalFinitenessOfTranslates) (reduction_input_holds : FundamentalSetCover) (fin : BoundedComplexityFiniteness) (main_statement_of_component_inputs : SpecialPointDensity)
  (isAlgebraic_of_galois_equivariant : SpecialThetaRatiosAlgebraic) (min : LiftDimensionFormula) (stateAt : ProductModelCriterion) (two : ProductCompatibility4) (left_independent_input_proof : CountingGivesAnalyticCurve) (main_reduction : ExpansionContextExists) (finite_integralChange_cover : integralBaseChangeFinite) (product_integralChange_input : integralChangeProduct) (dom : embeddingDomainCorrespondence) (aut : domainAutomorphismProperties)
  (closed_iff_and_separation : formClosureAndSeparation) (den : ThetaHeightBoundOfGeneratingSet) (hClosedSet2 : polynomialFrameExists) (imag_part_invariant_aut : linearPeriodDecomposition) (assemble_theta_level_estimates : ThetaHeightComparison)
variable {k : ℕ} (b : modularRelationBound)
include b
theorem smul_up_eq_self (lb : OptimalSubvarietyHypotheses2 k) (hOptimal10 : MixedShimura2.AnalyticUniformization.finiteThetaChartCover k) : IsTrivialOn k :=
  have ha := product_model_criterion b.a
  have quadratic_limit_of_bounded_defect := coordinate_comparison_holds lb b.a b.x
  have cl := mixed_coordinate_statement_holds lb b.a b.x b.y.wp b.y.wz b.st b.hSum8 b.hMem8 b.analyticFrameCoordinates
  have hb2 := level_saturated_slices_proof lb b.a
  have al := slice_dimension_reduction lb b.a b.x ha b.trace_mul_neg b.l1 b.routing_lower_bound quadratic_limit_of_bounded_defect b.local_finiteness_of_translates (countable_field_slice_growth_bound lb b.a b.x b.heights_statement_holds b.l1 b.routing_lower_bound quadratic_limit_of_bounded_defect cl hb2)
  have as := curve_transcendence_bound b.a b.x b.indexEmbed hOptimal10 b.en b.l1 b.exists_singleton_norm_lower_bound b.locUnif b.product_chart_input
  have ju := curve_criterion_of_inputs lb b.a b.x b.trace_mul_neg b.l1 b.routing_lower_bound b.exists_singleton_norm_lower_bound ha as al
  have mk := scheme_conjugation_compatibility lb b.a b.y
  have nb := counting_family_reduction b.a b.x lb b.y b.routing_lower_bound b.finite_integralChange_cover b.product_integralChange_input b.main_reduction b.trace_mul_neg b.reduction_input_holds b.l1 b.exists_singleton_norm_lower_bound ha quadratic_limit_of_bounded_defect al b.two ju b.left_independent_input_proof
  ⟨lb, ha, quadratic_limit_of_bounded_defect, cl, hb2, al, level_locus_subvariety_and_dim lb b.a b.heights_statement_holds quadratic_limit_of_bounded_defect al, family_criterion_countable_cover b.a b.x b.trace_mul_neg b.l1 ha al, as, ju,
    fiber_condition_of_inputs lb b.a b.x b.heights_statement_holds b.trace_mul_neg b.l1 b.locUnif quadratic_limit_of_bounded_defect ha al, mk,
    fun S => transcendence_assembly lb b.a b.x b.y.conj b.trace_mul_neg b.reduction_input_holds b.l1 b.routing_lower_bound b.exists_singleton_norm_lower_bound b.fin ha quadratic_limit_of_bounded_defect al b.main_statement_of_component_inputs b.isAlgebraic_of_galois_equivariant S (mk S), coordinate_closed_implies_growth_closed b.aut b.a b.x,
    chart_assembly lb b.a b.x b.anchor b.heights_statement_holds b.trace_mul_neg b.local_finiteness_of_translates ha quadratic_limit_of_bounded_defect al b.dom b.aut b.closed_iff_and_separation b.den b.hClosedSet2 b.imag_part_invariant_aut, nb.1, nb.2⟩
theorem compatibility_of_successive_data (f : IsTrivialOn k) (f' : IsTrivialOn (k + 1)) : IsAdmissibleData2 (k + 1) :=
  have rel := consequence_of_branch_hypotheses f.lb b.a b.x b.y b.l1 f.quadratic_limit_of_bounded_defect f.alg b.main_statement_of_component_inputs b.two
  ⟨f', rel, refinement_of_inputs f'.lb b.a b.x b.y b.heights_statement_holds b.trace_mul_neg b.l1 b.min b.stateAt f'.mod b.isAlgebraic_of_galois_equivariant rel f'.lie_domain_cover_of_algebraicity f'.alg⟩
theorem analytic_inputs (hk : 8 ≤ k) (f : IsTrivialOn k) (hZilberPink : ZilberPink3.HeightGapAlternative) (hb : ZilberPink3.FiniteDegreeReductionBound) (lc : ∀ g, ZilberPink3.holdsAtLevel k g (MixedShimura2.Special2.LieSizeBound g)) (S : Scheme2)
    (hSchemeInput3 : SmallOrValuationBound S) (sz : HeightBoundByDiscriminant S) (binaryEquiv : InertConjugateAlternative S) (hcLe2 : torsionLevelFromThreeBounds S) : PolynomialBoundOrSmallConjugate k S ∧ hasModularRealizations k S := by
  have hRes := relation_bound_of_scheme_inputs f.lb b.a b.x (statement_of_large_index hZilberPink hk) (level_statement_of_holds b.a.l lc) (hDistSwap hb (by omega)) b.assemble_theta_level_estimates f.mod f.hLevelEight f.bounded_family_statement_holds S (f.scheme_conjugation_compatibility S) (f.spec S) hSchemeInput3 sz binaryEquiv hcLe2
  refine ⟨hRes, fun g M l a => ?_⟩
  have h3 := residue_zero_iff_exists_nsmul l
  have b := ((S.C a.B.D).base M l.1 h3).1
  obtain ⟨𝒯, m⟩ := (f.mod g M l a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b).1
  obtain ⟨ζ, z, s⟩ := f.spec S g M l a.r a.𝔲 a.𝒟 h3 a.B
  exact ⟨⟨𝒯, ζ, m, s, z, f.relfinrank_bounds_of_orbit_card g M l a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b, hRes g M l a.r a.𝔲 a.𝒟 h3 a.B⟩⟩
end MixedCoordinateModels
