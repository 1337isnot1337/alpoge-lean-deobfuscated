/- Reading edition
Shows that a right inverse of an n by n complex matrix is bounded in terms of the size and
entries of the original matrix, under the ambient bounding framework.
-/

import P.SpecialPoints.B.BoundedDataInstancesForMatrices
import P.SpecialPoints.B.BoundedInverseMatrixEntries

set_option autoImplicit false
set_option exponentiation.threshold 999
namespace PureShimuraBounds2.QuantitativeReduction
open PureShimura2 PureShimuraBounds2.Y
theorem inverse_bounded_of_mul_eq_one [TenVarPoly] {n : ℕ} {P Q : SquareMatrix n ℂ} (i : P * Q = 1) : FieldInequalityAt ((Condition n).conj2 (Condition P)) (Condition Q) (affineLineGrading 1) :=
  haveI := bounded_of_step (S := (Condition n).conj2 (Condition P)) (T := (Condition n).conj2 (Condition P)) (U := Condition Q) 9 fun R b h =>
    Matrix.inv_eq_right_inv i ▸ (CoordPolynomial.bounded_matrix_inverse_holds R n P b h.1 h.2).2
  inferInstance
end PureShimuraBounds2.QuantitativeReduction
