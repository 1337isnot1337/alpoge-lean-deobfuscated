/- Reading edition
Defines expTower by iterating x ↦ 2^x. At ε = 1/(n+1), states rational abc with
multiplicative constant expTower 10 (2^15·(n+2)) and degree-d abc with
discriminant coefficient expTower 9 (2^(d+14)·(n+2)).
-/

import P.AdditionalResults.A.AbcAndUniformHeightStatements

section

namespace StatementData

def expTower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ expTower h x

def AbcWithTenLevels : Prop := ∀ n : ℕ, AbcInequalityAt (1 / (n + 1)) (expTower 10 (2 ^ 15 * (n + 2)) : ℕ)

def FieldAbcWithNineLevels : Prop := ∀ d n : ℕ, FieldInequalityAt d (1 / (n + 1)) (expTower 9 (2 ^ (d + 14) * (n + 2)) : ℕ)

end StatementData
