/- Reading edition
Defines iterated powers of two and formulates explicit tenfold tower bounds for
natural-number abc and ninefold tower bounds for number-field heights.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

@[expose] public section

namespace StatementData

def expTower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ expTower h x

def AbcWithTenLevels : Prop := ∀ n : ℕ, AbcInequalityAt (1 / (n + 1)) (expTower 10 (2 ^ 15 * (n + 2)) : ℕ)

def FieldAbcWithNineLevels : Prop := ∀ d n : ℕ, FieldInequalityAt d (1 / (n + 1)) (expTower 9 (2 ^ (d + 14) * (n + 2)) : ℕ)

end StatementData
