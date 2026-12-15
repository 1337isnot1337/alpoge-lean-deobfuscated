/- Reading edition
Derives polynomial radical, consecutive product radical, powerful part, and smooth part
bounds from a Thue-type modulus T together with listed auxiliary hypotheses.
-/

module
public import P.Arithmetic.P.PolynomialRadicalAndPrimePartEstimates

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults ArithmeticCore.ExplicitTowerInstances

variable {T : ℕ → ℕ → ℕ}

theorem polynomial_radical_of_hyp (hT : squarefreeFormHeightFamily T) (h : PolynomialRadicalFromFormHeight) :
    polynomialRadicalBound (polyRadicalConstant T) :=
  h T hT

theorem consecutive_radical_of_hyps (hT : squarefreeFormHeightFamily T) (h₁ : PolynomialRadicalFromFormHeight)
    (h₂ : RisingFactorialCoefficientBound) (h₃ : IntervalRadicalFromPolynomial) :
    ConsecutiveProductRadicalBound2 (intervalRadicalConstant T) :=
  h₃ h₂ _ (h₁ T hT)

theorem consecutive_powerful_of_hyps (hT : squarefreeFormHeightFamily T) (h₁ : PolynomialRadicalFromFormHeight)
    (h₂ : RisingFactorialCoefficientBound) (h₃ : IntervalRadicalFromPolynomial) (h₄ : PowerfulPartRadicalSquareBound)
    (h₅ : NaturalRadicalProductBound) (h₆ : IntervalProductFromRadicalBound) :
    intervalProductBound (intervalProductConstantFromHeight T) :=
  h₆ h₄ h₅ _ (consecutive_radical_of_hyps hT h₁ h₂ h₃)

theorem polynomial_smooth_of_hyps (hT : squarefreeFormHeightFamily T) (h₁ : PolynomialRadicalFromFormHeight) (h₂ : RadicalMulSPartBound)
    (h₃ : polynomialEvalAbsBound) (h₄ : polynomialSPartFromRadical) : polynomialSPartBound (polySPartConstantFromHeight T) :=
  h₄ h₂ h₃ _ (h₁ T hT)

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
