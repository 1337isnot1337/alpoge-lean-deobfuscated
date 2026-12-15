/- Reading edition
Defines eventual unbounded growth of the diameter of sets of distinct factors whose
product is a factorial and reduces it to polynomial factorial finiteness.
-/

module
public import P.Arithmetic.S.SquarefreeGapAndPrimePowerFunctions

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData ArithmeticResults

def FactorialFactorSetDiameterGrowth : Prop :=
  ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ s : Finset ℕ, 2 ≤ s.card →
    ∏ a ∈ s, a = Nat.factorial n → ∃ a ∈ s, ∃ b ∈ s, a + m < b

def PolynomialFinitenessToFactorSpread : Prop := PolynomialFactorialFiniteness → FactorialFactorSetDiameterGrowth

end ArithmeticCore.ExplicitTowerInstances
