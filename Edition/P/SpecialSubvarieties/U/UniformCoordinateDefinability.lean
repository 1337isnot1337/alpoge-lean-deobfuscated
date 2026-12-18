/- Reading edition
Proves uniform polynomial definability of period coordinates in bounded families and
derives lifted counting statements, assembling earlier components into the counting and
paired counting results.
-/

import P.SpecialSubvarieties.R.RawRecordIndexBounds
import P.SpecialSubvarieties.A.AnalyticCurveCountingProofs
import P.SpecialSubvarieties.P.PolynomialDegreeMatrices
import P.SpecialSubvarieties.L.LevelFunctionAndReductionCounting
import P.SpecialPoints.P.ParametrizationAndLiftCountingAssembly
import P.SpecialPoints.A.AnalyticLiftingWithCongruenceMonodromy
import P.SpecialPoints.M.MonodromyNilpotenceAndLiftGrowth
import P.SpecialPoints.P.PeriodicReductionAndPolynomialGrowth
import P.SpecialPoints.C.ComplexAdjointFlowsAndWeightEstimates
import P.SpecialPoints.C.CompatibleWeightsForCombinedFlows
import P.SpecialPoints.W.WeightedBoundsForNilpotentTranslations
import P.PureShimura.M.MatrixExponentialProperties
import P.SpecialSubvarieties.M.MainTheoremFromGrowthBound
import P.SpecialSubvarieties.S.SecondaryBranchCombinedConclusion

set_option autoImplicit false
namespace ShimuraComponentBounds.C
open PureShimura2 MixedShimura3 PureShimuraBounds2 PureShimuraBounds2.HeightSizeComparisons
open ZilberPink3.C GrowthBounds.P in
theorem uniform_coordinate_definability : PfaffianTupleParametrization := ShimuraComponentBounds.Proof3.uniform_coordinate_definability profileMoment (thetaDecomposition_holds profileMoment) theta_tail_estimate GrowthBounds.RegularZeroBounds.algebraic_extension_zero_bound GrowthBounds.RegularZeroBounds.complex_degree_closure_rules reduced_siegel_parametrization BoundedFrobeniusPrime.selectCoordinateBlock BoundedResidueBasisDegree.exists_int_lift_of_reduction (arithmeticSubgroup.nz GrowthBounds.E.theta_tail_estimate_proof) PeriodDomainCompatibility.coe
  (ThetaDifferentialClosure.thetaDifferentialClosure_proof profileMoment (thetaDecomposition_holds profileMoment) theta_quartic_addition_holds theta_tail_estimate quartic_theta_moment_degree_bound ThetaSeriesAnalyticDerivative.theta_series_analytic_derivative) (LocalIntegrality2.fourierJacobi_coefficient_proof ContDiffExponentialPowerSeries.quadratic_sub_and_cross_bounds BoundedResidueBasisDegree.exists_int_lift_of_reduction profileMoment theta_tail_estimate) TaggedLimitProperty.ultralimitFiltration
variable (a : OptimalSubvarietyInputs) (b : LieAndAnalyticInputs) (algebraic_height_properties : K.algebraicHeightProperties) (hStepAux5 : HeightSizeComparisons.EventualDomainAndChartBounds) (ac : ThetaChartSetup.ChartsFromBoundedThetaData) (hRelation3 : ∀ g M, ZilberPink3.logT 5 g M → GrowthBounds.Good g M (GrowthBounds.E 20 M))
  {F : ℕ → ℕ} {S : Scheme2} (G : StrongGrowth F) (ge : EffectiveDomainAndChartBounds F) (inner_frame_apply_eq_matrix_sum : ThetaChartSetup.BoundedThetaSetupExists F S)
include b hStepAux5 ac hRelation3 G ge inner_frame_apply_eq_matrix_sum
theorem branchProperty_of_iterate : RecordCountingBound (hxPolar F) S :=
  have k := ChartBounds.k1_2 b.relfinrank_bounds_of_orbit_card b.estimateData
  have H : AnalyticDiscComparisons.PointCountHypotheses := ⟨b.ch, b.aut, PureShimura2.N.MatrixExponential.exp_properties, b.chartBound_scale⟩
  main_statement_holds4 H b.holomorphic_axioms_of_frame everyAtom.leadingCoefficientSpace AnalyticUnitComparison.tagCoordMap (PolynomialFiberBounds.ack_growth_of_bounded_parameters) (FrameGraph.pow_bound_le_counting_bound BoxBasisDegreeBounds.one2 BoxBasisDegreeBounds.auxiliary_bound_of_function_estimate)
    (TorusAnalyticVanishing.lift b.chartBound_scale b.c2 (scaleFactor5.Ab.eq_zero_of_eventually_zero_convex b.chartBound_scale b.mod) fun D => ⟨(b.estimateData D).2.2.1, (b.estimateData D).1⟩) UniformResiduesBelowDepth.wittVariables (AnalyticDiscComparisons.growth_consequence_of_point_hypotheses H)
    (NilpotentOrbitEstimates.relfinrank_bounds_of_orbit_card k ChartBounds.shiftedCentralBlock (ChartBounds.finiteness_of_uniform_weight_bounds k hStepAux5) (RationalSlTwoWeights.compatible_weights_of_flow_estimates hStepAux5 k ChartBounds.shiftedCentralBlock)) RationalSlTwoWeights.sum_single_mul_eq ac GrowthBounds.C.small_point_count_proof ZilberPink3.C.PeriodDomainCompatibility.coe ZilberPink3.C.ThetaSeriesAnalyticDerivative.theta_series_analytic_derivative
    (Siegel2.AnalyticUniformization.siegel_analyticity_proof Siegel2.AnalyticUniformization.place_extension Siegel2.AnalyticUniformization.complex_structure_of_siegel_point Siegel2.AnalyticUniformization.siegel_action_properties) hRelation3 F S uniform_coordinate_definability G ge inner_frame_apply_eq_matrix_sum
include a algebraic_height_properties
theorem all (l1 : SpecialSubvarietyAxioms) (routing_lower_bound : SpecialLocalParametrization) (fx : BoundedComplexityFiniteness) (prod_pow_bounds : Siegel2.N.SiegelReductionBound2) (ms : MixedShimura2.BoundedLieEquationsStatement) (re : PureShimuraBounds2.AdaptedPolynomialBasis F) :
    AnalyticCurveCounting (hxPolar (hxPolar F)) S ∧ PairedCurveCounting (hxPolar (hxPolar F)) S ∧ SmallPointCounting (hxPolar (hxPolar F)) S :=
  have g := ground_iterate99 G.toMonotoneWithAckermannLowerBound
  have r := branchProperty_of_iterate b hStepAux5 ac hRelation3 G ge inner_frame_apply_eq_matrix_sum
  have d := reduction_counting_holds a ms b.overflow_le_bucket_capacity G.toMonotoneWithAckermannLowerBound re (growth_property_of_reduction a algebraic_height_properties G.toMonotoneWithAckermannLowerBound)
  have c := Geodesic.assembly_of_inputs a b l1 prod_pow_bounds routing_lower_bound _ S Setup7.rel g r (growth_property_of_reduction a algebraic_height_properties g) d
  ⟨c.1, c.2, Geodesic.smallPointCounting_iterate a b l1 Setup7.rel g prod_pow_bounds r d fx⟩
end ShimuraComponentBounds.C
