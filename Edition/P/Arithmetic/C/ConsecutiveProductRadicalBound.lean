/- Reading edition
Defines the property that a function c bounds n^(k − 1 − 1/(j+1)) by c(k,j) times the
radical of the product of the k consecutive integers after n.
-/

module
public import P.Arithmetic.S.SquarefreeGapAndPrimePowerFunctions

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData

def ConsecutiveProductRadicalBound2 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (n : ℝ) ^ ((k : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
      (c k j : ℝ) * (abcRadical (∏ m ∈ Finset.Ioc n (n + k), m) : ℝ)

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
