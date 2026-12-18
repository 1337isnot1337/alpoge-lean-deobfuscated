/- Reading edition
States abc with ε = 1/(n+1) and a height-3 tower on 12n+90, and degree-d abc with a
height-2 tower on 2500·2^d·(n+2). For positive coprime a, b with c = a+b ≥ 4 and L =
log₂ log₂ log₂ c > 78, the log gap bound is log c − log rad(abc) ≤ 12 log c/(L−78).
-/

import P.AdditionalResults.T.TowerBoundAbcStatements

section

namespace StatementData

def RationalAbcInequality : Prop := ∀ n : ℕ, AbcInequalityAt (1 / (n + 1)) (expTower 3 (12 * n + 90) : ℕ)

def AbcLogarithmicGap : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  78 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c - Real.log (abcRadical (a * b * c)) ≤ 12 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 78)

def NumberFieldAbcDoubleTower : Prop := ∀ d t : ℕ, FieldInequalityAt d (1 / (t + 1)) (expTower 2 (2500 * 2 ^ d * (t + 2)) : ℕ)

end StatementData
