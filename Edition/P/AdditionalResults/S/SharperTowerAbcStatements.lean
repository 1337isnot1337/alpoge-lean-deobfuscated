/- Reading edition
States sharper explicit abc and uniform height inequalities with towers of heights three
and two, plus a triple-logarithmic bound on how far log c can exceed the log of the
radical.
-/

import P.AdditionalResults.T.TowerBoundAbcStatements

section

namespace StatementData

def RationalAbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt2 (1 / (n + 1)) (expTower 3 (12 * n + 90) : ℕ)

def AbcLogarithmicGap : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  78 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c - Real.log (naturalRadical2 (a * b * c)) ≤ 12 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 78)

def UniformDoubleTower : Prop := ∀ d t : ℕ, FieldInequalityAt d (1 / (t + 1)) (expTower 2 (2500 * 2 ^ d * (t + 2)) : ℕ)

end StatementData
