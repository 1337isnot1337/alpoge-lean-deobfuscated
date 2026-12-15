/- Reading edition
Derives frame selection, specialization lifting, bounded equivalence, coordinate height
and automorphism estimates from the supplied collection of analytic and algebraic
hypotheses.
-/

import P.SpecialPoints.I.IntegralSizeFromCongruenceRepresentatives

set_option autoImplicit false
namespace PureShimuraBounds2.Z.everyAtom
open PureShimura2 PureShimura2.Z
variable (o : CompatibilityConditions)
include o
theorem level2 : uniformGeneralTypeBound := logT.level2 o.cn o.height_bound_of_offdiag o.a2 PureShimura2.Z.A.galois_invariant_mem_definingIdeal (logT.is_galois_of_algebraic_alg_closed o.hk o.pc)
theorem model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain := EqualityExpansion.evaluationProof o.idealUnit
theorem height_bound_of_growth_and_placement : FrameProjectionLifting := EqualityExpansion.height_bound_of_growth_and_placement o.p1 o.p2
theorem polynomial_bezout_preparation : PolynomialBezoutPreparation := BoundedRatios.polynomial_bezout_preparation o.p1 o.p2 o.hStep16
theorem bounded_equiv_of_indep_specialization : ClassificationStatement := BoundedRatios.bounded_equiv_of_indep_specialization o.p1 o.p2 o.hStep16 (height_bound_of_growth_and_placement o)
theorem pow_bound_le_counting_bound : BoundedPolynomialForIntegrality := Estimates32.pow_bound_le_counting_bound o.a2 o.p1 o.p2
theorem theta_ratio_bound_of_congruence : ValuativeCongruenceLevel := ThetaRatiosAndUnitValues.theta_ratio_bound_of_congruence (logT.theta_congruence_up_to_sign o.cn o.height_bound_of_offdiag PureShimura2.Z.A.den PureShimura2.Z.A.hPolar)
theorem eventual_height_le_epsilon_mul : AuxiliaryHeightSublinear := have i := PureShimuraBounds2.K.SupportingConsequences.defectIdeal K.everyAtom.polynomial_matrix_degree_bounds K.everyAtom.kerFixedField K.everyAtom.coordinate_height_transfer K.everyAtom.complex_equivalence_extension K.everyAtom.complex_fiber_witnesses
  have y := Estimates32.relation_ideal_bounded_generators i o.f1 o.a2 o.p1 o.hStep16
  FrameHeightCriterion.frame_height_criterion_of_decay o.h0 o.f1 o.p1 o.hStep16 o.extendModuli Morphism3.htBound6 (polynomial_bezout_preparation o) (height_bound_of_growth_and_placement o) (ValuationComparisonTransfer.valuation_transfer_of_grid_decay o.idealUnit o.a2 o.f1 o.p1)
    (ValuationRingEtaleCharts.etale_charts_of_grid_decay o.f1 (IndexBound.transfer_of_complex_extension_inputs y i K.everyAtom.polynomial_matrix_degree_bounds K.everyAtom.complex_equivalence_extension) y) Estimates32.abs2 (Estimates32.finite_generic_specializations o.p1 o.hStep16)
theorem of_auxiliary_inputs : ExistsAdaptedTranscendenceBasis := Place2.of_auxiliary_inputs o.hFinMod o.cn (Lower.normalization_scale (PureShimura2.Z.everyAtom.theta_size_bound o.cn o.height_bound_of_offdiag o.guardedPhi) o.cn) (logT.exists_int_lift_of_reduction o.hFinMod o.ci)
  (RelationPropagation.local_relation_propagation o.t1 L.bounded_frobenius_prime_holds L.domain_automorphism_properties3 o.analytic_charts_of_domain_properties o.arc_bound_of_chart_properties o.horizontalPoints) (level2 o) GeneralizedWronskians.pow GeneralizedWronskians.nonvanishing_wronskian_statement GeneralizedWronskians.wronskian_scaling_ack_bound (PolynomialChartFunctions.zero_estimate_assembly o.cn) ThetaNormalization3.derivative_transfer_holds
end PureShimuraBounds2.Z.everyAtom
