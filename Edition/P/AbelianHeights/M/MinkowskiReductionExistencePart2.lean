/- Reading edition
Combines a diagonal comparison and an integral triangular reduction to prove every
positive definite real matrix is unimodularly equivalent to a Minkowski-reduced form with
ordered diagonal and comparable quadratic form.
-/

module

public import P.AbelianHeights.T.ThetaProductSurjectivityStatements
public import P.AdditionalResults.I.IntegralTriangularReduction
public import P.AdditionalResults.Q.QuadraticFormDiagonalComparison

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem minkowski_reduction_exists : minkowskiReductionExists :=
  PolynomialHeightBounds.levelReduction2.diagonal_comparison_of_reduction PolynomialHeightBounds.levelReduction2.integral_triangular_reduction

end ArithmeticCore.AbelianHeights2
