/- Reading edition
States that every positive definite real symmetric matrix is congruent by an integer
unimodular matrix to one satisfying the reduced triangular factorization condition.
-/

module

public import P.Arithmetic.R.ReducedQuadraticFormComparisonBounds
public import P.AdditionalResults.I.IntegralTriangularReduction

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ArithmeticCore.HeightUnderFieldExtension

open Matrix

theorem exists_unimodular_reduced_form {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ IsTriangularReduced (integralCongruence U Y) :=
  PolynomialHeightBounds.levelReduction2.integral_triangular_reduction g Y hY

end ArithmeticCore.HeightUnderFieldExtension
