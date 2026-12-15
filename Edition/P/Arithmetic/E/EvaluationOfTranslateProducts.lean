/- Reading edition
Shows that evaluating a finite product of polynomial translates at an integer gives the
product of the original polynomial’s values at the shifted integers.
-/

module
public import P.Arithmetic.S.SeparatedTranslateProductConditions

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

theorem translate_product_eval : TranslateProductEval := by
  intro f S m
  simp [shiftedProduct, Polynomial.eval_prod, Polynomial.eval_comp]

end ArithmeticCore.PolynomialValues2
