/- Reading edition
Combines polynomial solution estimates for j = 0 or 1728 to characterize admissible power
series by scaled coefficient evaluations of integer polynomials with explicit degree and
coefficient bounds.
-/

module
public import P.Consequences.F.FormalSolutionsAtExceptionalJValues
public import P.Consequences.S.SpecialJPolynomialAssembly
public import P.Consequences.S.SpecialJSeriesCoefficientBounds

@[expose] public section

namespace ArithmeticResults

theorem exceptional_j_series_polynomial_bounds : AdaptedLiftCoefficientFormula :=
  special_j_series_assembly exceptional_j_polynomial_solution special_j_series_coeff_bounds

end ArithmeticResults
