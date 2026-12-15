/- Reading edition
Defines a triple exponential abc bound, a corresponding inequality involving three
iterated binary logarithms, and a double exponential height conductor bound.
-/

module
public import P.AdditionalResults.E.ExplicitAbcTowerBounds

@[expose] public section

namespace StatementData

def RationalAbcInequality : Prop := ∀ n : ℕ, AbcInequalityAt (1 / (n + 1)) (expTower 3 (12 * n + 90) : ℕ)

def AbcLogarithmicGap : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  78 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c - Real.log (abcRadical (a * b * c)) ≤ 12 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 78)

def NumberFieldAbcDoubleTower : Prop := ∀ d t : ℕ, FieldInequalityAt d (1 / (t + 1)) (expTower 2 (2500 * 2 ^ d * (t + 2)) : ℕ)

end StatementData
