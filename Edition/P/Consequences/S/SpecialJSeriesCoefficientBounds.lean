/- Reading edition
Combines auxiliary estimates to clear denominators and bound integer coefficients of the
parameter polynomials defining formal solutions at j = 0 or 1728.
-/

module
public import P.Consequences.S.SpecialJLiftCoefficientEstimates
public import P.Consequences.S.ScaledPolynomialCoefficientBounds
public import P.Consequences.W.WeightedBoundsForModularDifferentialSeries
public import P.Consequences.S.SpecialJSchwarzianCoefficientRecursion

@[expose] public section

namespace ArithmeticResults

theorem special_j_series_coeff_bounds : AdaptedLiftPolynomialSizeBounds :=
  adapted_lift_coeff_bound_reduction special_j_coefficient_recursion scaled_coeff_bound_rules
    (weighted_bound_of_polynomial_bounds scaled_coeff_bound_rules)

end ArithmeticResults
