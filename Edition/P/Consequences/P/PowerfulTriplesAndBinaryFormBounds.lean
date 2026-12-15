/- Reading edition
Defines short interval exclusion of three powerful integers and a uniform lower bound for
separable binary form values, together with their proposed implications from a radical
estimate.
-/

module
public import P.Consequences.A.AbcSquarefreePolynomialValues
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences

@[expose] public section

noncomputable section

namespace ArithmeticResults

open Real Polynomial StatementData

def PowerfulTripleGap : Prop :=
  ∃ η > (0 : ℝ), ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ m₁ m₂ m₃ : ℕ, x ≤ m₁ → m₁ < m₂ → m₂ < m₃ →
    (m₃ : ℝ) ≤ x + x ^ η → ¬ (IsPowerful (m₁ : ℤ) ∧ IsPowerful (m₂ : ℤ) ∧ IsPowerful (m₃ : ℤ))

def BinaryFormValueLowerBound : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = n → ∀ jetNorm : ℝ, 2 ≤ jetNorm → (∀ i, |(f.coeff i : ℝ)| ≤ jetNorm) → ∀ a b : ℤ, IsCoprime a b →
      homogenizedEval2 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε) ≤ jetNorm ^ A * |(homogenizedEval2 f a b : ℝ)|

def RadicalImpliesPowerfulTripleGap : Prop := SquarefreeValues.polynomialAbcBound → PowerfulTripleGap

def RadicalImpliesBinaryFormValueBound : Prop := SquarefreeValues.polynomialAbcBound → BinaryFormValueLowerBound

end ArithmeticResults
