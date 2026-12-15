/- Reading edition
Defines a uniform lower bound for nonzero degree n homogenizations of separable integer
polynomials of degree n or n−1 and its implication from a radical bound.
-/

module
public import P.Consequences.P.PowerfulTriplesAndBinaryFormBounds
public import P.Consequences.U.UniformAbcDiophantineConsequences

@[expose] public section

noncomputable section

namespace ArithmeticResults

open Real Polynomial StatementData

def HomogeneousValueBoundWithDegreeGap : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree ≤ n → n ≤ f.natDegree + 1 → ∀ jetNorm : ℝ, 2 ≤ jetNorm → (∀ i, |(f.coeff i : ℝ)| ≤ jetNorm) →
      ∀ a b : ℤ, IsCoprime a b → homogeneousEval2 n f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε) ≤ jetNorm ^ A * |((homogeneousEval2 n f a b : ℤ) : ℝ)|

def RadicalImpliesDegreeGapValueBound : Prop := SquarefreeValues.polynomialAbcBound → HomogeneousValueBoundWithDegreeGap

end ArithmeticResults
