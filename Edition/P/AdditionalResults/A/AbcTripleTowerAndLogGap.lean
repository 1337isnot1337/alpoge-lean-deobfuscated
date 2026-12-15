/- Reading edition
Defines an abc bound with triple exponential input 36n + 180 and a logarithmic radical gap
bound with iterated logarithm threshold 144.
-/

module
public import P.AdditionalResults.E.ExplicitAbcTowerBounds

@[expose] public section

namespace StatementData

def AbcTripleTowerThirtySix : Prop := ∀ n : ℕ, AbcInequalityAt (1 / (n + 1)) (expTower 3 (36 * n + 180) : ℕ)

def AbcTripleLogGapThirtySix : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  144 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c - Real.log (abcRadical (a * b * c)) ≤ 36 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 144)

end StatementData
