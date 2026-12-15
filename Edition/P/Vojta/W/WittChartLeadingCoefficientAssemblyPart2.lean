/- Reading edition
Combines implicit Witt approximation, translation invariance, support weight bounds, and
triangular substitution formulas to obtain a chart representation of leading coefficients.
-/

module
public import P.Vojta.B.BaseGrowthIterationEstimates
public import P.Vojta.D.DoubleExponentialChartRowTailPart2
public import P.Vojta.W.WeightedCountingFromChartTailsPart2
public import P.Vojta.P.PolynomialWittNewtonSolutionsPart2
public import P.Vojta.A.AuxiliaryExistenceFromNewtonReductionPart2
public import P.Vojta.W.WeightedWittPerturbationInitialFormsPart2
public import P.Vojta.W.WittWeightIdealTaylorEstimatesPart2
public import P.Vojta.W.WeightedWittImplicitLiftingPart2
public import P.Vojta.G.GenericLiftingFromRegularWittLiftingPart2
public import P.Vojta.W.WittInitialFormTranslationInvariancePart3
public import P.Vojta.W.WittPerturbationNormalDegreePart2
public import P.Vojta.T.TriangularWittLeadingCoefficientsPart2
public import P.Vojta.W.WittPerturbationCoefficientBoundsPart2
public import P.Vojta.N.NormalizedWittChartTensorBoundPart2
public import P.Arithmetic.A.AuxiliaryPolynomialAssemblyPart2
public import P.Arithmetic.C.ChartWeightSeriesNormalizationPart2
public import P.Arithmetic.C.ChartRowWeightUpperTailPart2
public import P.Arithmetic.C.ChartRowWeightLowerTailPart2
public import P.Arithmetic.W.WeightedWittPowerSubstitutionPart2
public import P.Arithmetic.T.TruncatedWittUnitNormalizationPart2
public import P.Arithmetic.W.WeightedHomogenizationIdentityPart2
public import P.Arithmetic.Z.ZeroExponentWittReductionPart2
public import P.Arithmetic.C.CoprimeWittExponentReductionPart2
public import P.Arithmetic.H.HomogenizedUnitShiftReductionPart2

@[expose] public section

namespace ArithmeticCore.V.FourPointHypotheses

theorem growth_properties_hold3 : GrowthIterationProperties := growth_properties

theorem chart_row_lower_tail_bound_holds : ChartRowLowerTailBound := chart_row_lower_tail_bound

theorem weighted_chart_count_bound_holds : WeightedChartCountBound :=
  counting_from_chart_weight_tails
    (fun p _ => ArithmeticCore.UniformSelection.AuxVar.chart_tail_bounds_of_components p (ArithmeticCore.UniformSelection.AuxVar.chart_weight_normalization p)
      (ArithmeticCore.UniformSelection.AuxVar.chart_weight_upper_tail_bound p) (ArithmeticCore.UniformSelection.AuxVar.chart_weight_lower_tail_bound2 p))
    chart_row_lower_tail_bound_holds

theorem newton_lift_polynomial_statement_holds : NewtonLiftPolynomialsExist := bounded_witt_jacobian_inversion

theorem exists_weighted_witt_auxiliary : WeightedWittAuxiliaryExists :=
  newton_reduction_of_chart_inputs
    (fun p _ K _ _ => ⟨ArithmeticCore.UniformSelection.AuxVar.chartPolynomial p K,
      ArithmeticCore.UniformSelection.Approximation3.approximation_field_condition p K ArithmeticCore.UniformSelection.Approximation3.weighted_homogenization,
      ArithmeticCore.UniformSelection.Approximation3.approximation_over_prime_characteristic p K (ArithmeticCore.UniformSelection.Approximation3.truncated_witt_normalization p) ArithmeticCore.UniformSelection.Approximation3.weighted_homogenization,
      ArithmeticCore.UniformSelection.Approximation3.prime_characteristic_approximation_property p K (ArithmeticCore.UniformSelection.Approximation3.truncated_witt_normalization p) ArithmeticCore.UniformSelection.Approximation3.weighted_homogenization⟩)
    weighted_chart_count_bound_holds newton_lift_polynomial_statement_holds

theorem leading_component_pullback_holds : LeadingComponentPullback := perturbation_initial_form_formula

theorem weighted_perturbation_chain_rule : PerturbationStabilityStatement := weighted_perturbation_chain_rule2

theorem witt_approximation_holds : WittApproximation := regular_lifting_from_chain_rule weighted_perturbation_chain_rule

theorem generic_witt_approximation_holds : GenericWittApproximation := generic_lifting_from_regular witt_approximation_holds

theorem translation_invariance : BaseChangeCompatibility3 := translation_invariance_from_perturbations weighted_perturbation_chain_rule leading_component_pullback_holds

theorem normal_degree_bound_holds : NormalDegreeLowerBound := normal_degree_bound_of_witt_approximation weighted_perturbation_chain_rule leading_component_pullback_holds witt_approximation_holds

theorem triangular : Basic2 := triangular_derivative_family_holds

theorem scaled_component_representation_holds : ScaledComponentRepresentation := coefficient_formula_from_perturbations weighted_perturbation_chain_rule leading_component_pullback_holds

theorem adapted_rescaling_representation_holds : AdaptedRescalingRepresentation :=
  adapted_rescaling_of_leading_form_bounds translation_invariance normal_degree_bound_holds triangular scaled_component_representation_holds

end ArithmeticCore.V.FourPointHypotheses
