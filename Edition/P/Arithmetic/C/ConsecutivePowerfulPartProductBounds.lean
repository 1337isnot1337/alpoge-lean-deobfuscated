/- Reading edition
Defines a product bound for powerful parts of consecutive integers and reduces it to
radical inequalities and a polynomial value radical lower bound.
-/

module
public import P.Arithmetic.S.SquarefreeGapAndPrimePowerFunctions
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData ArithmeticResults

def ConsecutivePowerfulPartProductBound : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (squarefullPart m : ℝ)) ≤ C * (n : ℝ) ^ (2 + ε)

def PowerfulPartRadicalSquareBound : Prop :=
  ∀ m : ℕ, 0 < m → squarefullPart m * abcRadical m ^ 2 ≤ m ^ 2

def NaturalRadicalProductBound : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ), abcRadical (∏ i ∈ s, f i) ≤ ∏ i ∈ s, abcRadical (f i)

def ConsecutiveProductRadicalLowerBound : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((k : ℝ) - 1 - ε) ≤ abcRadical (∏ m ∈ Finset.Ioc n (n + k), m)

def PolynomialToConsecutiveRadicalBound : Prop := PolynomialValueRadicalLowerBound → ConsecutiveProductRadicalLowerBound

def RadicalToPowerfulPartProductBound : Prop :=
  PowerfulPartRadicalSquareBound → NaturalRadicalProductBound → ConsecutiveProductRadicalLowerBound → ConsecutivePowerfulPartProductBound

end ArithmeticCore.ExplicitTowerInstances
