/- Reading edition
Shows that evaluating the weighted homogenization of an integer polynomial at (a, 1)
recovers its ordinary value at a.
-/

module
public import P.Arithmetic.S.SeparatedTranslateProductConditions

@[expose] public section

namespace ArithmeticCore.PolynomialValues2
open Polynomial

theorem homogenization_at_one : HomogenizationAtOne := by
  intro g a
  unfold ArithmeticResults.homogenizedEval2
  simp only [one_pow, mul_one]
  rw [eval_eq_sum_range]

end ArithmeticCore.PolynomialValues2
