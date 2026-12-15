/- Reading edition
Instantiates polynomial radical, consecutive product radical, powerful part, and smooth
part bounds from a Thue-type modulus T, and shows the resulting bound functions are
computable.
-/

module
public import P.Arithmetic.P.PolynomialBoundsFromHypotheses
public import P.Arithmetic.P.PowerfulPartTimesRadicalSquared
public import P.Arithmetic.N.NaturalRadicalProductInequality
public import P.Arithmetic.R.RadicalTimesFinitePrimePart
public import P.Arithmetic.P.PolynomialRadicalFromFormHeight
public import P.Arithmetic.R.RisingFactorialCoefficientBound
public import P.Arithmetic.C.ConsecutiveProductRadicalReduction
public import P.Arithmetic.I.IntervalRadicalToProductEstimate
public import P.Arithmetic.P.PolynomialEvaluationBound
public import P.Arithmetic.P.PolynomialSmoothPartProof
public import P.Arithmetic.P.PolynomialRadicalConstantComputability

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults ArithmeticCore.ExplicitTowerInstances

variable {T : ℕ → ℕ → ℕ}

theorem polynomial_radical_bound_instance (hT : squarefreeFormHeightFamily T) : polynomialRadicalBound (polyRadicalConstant T) :=
  polynomial_radical_of_hyp hT poly_radical_of_form_height

theorem consecutive_radical_bound_instance (hT : squarefreeFormHeightFamily T) :
    ConsecutiveProductRadicalBound2 (intervalRadicalConstant T) :=
  consecutive_radical_of_hyps hT poly_radical_of_form_height rising_factorial_abs_coeff_le interval_radical_of_poly_radical

theorem consecutive_powerful_part_instance (hT : squarefreeFormHeightFamily T) :
    intervalProductBound (intervalProductConstantFromHeight T) :=
  consecutive_powerful_of_hyps hT poly_radical_of_form_height rising_factorial_abs_coeff_le interval_radical_of_poly_radical
    powerful_part_mul_radical_sq_le radical_prod_le_prod_radical interval_product_of_radical_bound

theorem polynomial_smooth_part_instance (hT : squarefreeFormHeightFamily T) : polynomialSPartBound (polySPartConstantFromHeight T) :=
  polynomial_smooth_of_hyps hT poly_radical_of_form_height radical_mul_s_part_le poly_eval_bound_proof polynomial_smooth_part_proof

theorem instance_bounds_computable (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => polyRadicalConstant T x.1 x.2.1 x.2.2) ∧
      Computable₂ (intervalRadicalConstant T) ∧ Computable₂ (intervalProductConstantFromHeight T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => polySPartConstantFromHeight T x.1 x.2.1 x.2.2) :=
  computable_poly_bound_constants T hT

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
