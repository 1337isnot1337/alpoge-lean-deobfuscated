/- Reading edition
Defines iterated exponential towers and states explicit abc and uniform height
inequalities whose constants are towers of heights ten and nine in the precision parameter
and the degree.
-/

import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariantsPart2

section

namespace StatementData

def expTower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ expTower h x

def AbcWithTenLevels : Prop := ∀ n : ℕ, AbcInequalityAt (1 / (n + 1)) (expTower 10 (2 ^ 15 * (n + 2)) : ℕ)

def FieldAbcWithNineLevels : Prop := ∀ d n : ℕ, FieldInequalityAt d (1 / (n + 1)) (expTower 9 (2 ^ (d + 14) * (n + 2)) : ℕ)

end StatementData
