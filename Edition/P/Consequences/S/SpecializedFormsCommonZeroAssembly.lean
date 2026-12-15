/- Reading edition
Combines Taylor and Hankel determinant specialization, algebraic power series
approximation and auxiliary estimates to establish the specialized forms common zero
property.
-/

module
public import P.Consequences.S.SeriesDerivativeAndLiftedGrowthBounds
public import P.Consequences.S.SpecializationOfDirectionalTaylorSeries
public import P.Consequences.S.SpecializationOfTaylorHankelDeterminants
public import P.Consequences.A.AlgebraicPowerSeriesApproximation
public import P.Consequences.T.TaylorSeriesAtCurvePoints
public import P.Consequences.L.LinearSubstitutionDegreeBounds
public import P.Consequences.V.VanishingOfConstantDifferentialSums

@[expose] public section

namespace ArithmeticResults.Curves2

theorem specialized_forms_common_zero : EvaluationVanishingAssembly :=
  assemble_lifted_curve_bounds specialized_directional_taylor_series specialize_taylor_hankel_det
    exists_bounded_algebraic_approximation local_taylor_expansion_of_valuation growth_bound_of_linear_substitution
    constant_differential_sums_eq_zero

end ArithmeticResults.Curves2
