/- Reading edition
P.M44076 · The two halves of the reduction theorem

P.M37766 derives an ordered, comparable basis from the triangular reduction. P.M20817
proves the triangular reduction without further hypotheses. Source lines 15–16 apply the
first to the second. The statement minkowskiReductionExists is ReducedBasisExists from
P.M97218 with UᵀYU written out.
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
