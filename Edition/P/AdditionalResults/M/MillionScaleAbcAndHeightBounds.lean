/- Reading edition
Defines triple exponential abc and double exponential height conductor bounds with
respective tower inputs 10⁶(n + 2) and 500000·2ᵈ(t + 2).
-/

module
public import P.AdditionalResults.E.ExplicitAbcTowerBounds

@[expose] public section

namespace StatementData

def AbcTripleTowerMillion : Prop := ∀ n : ℕ, AbcInequalityAt (1 / (n + 1)) (expTower 3 (10 ^ 6 * (n + 2)) : ℕ)

def HeightDoubleTowerHalfMillion : Prop := ∀ d t : ℕ, FieldInequalityAt d (1 / (t + 1)) (expTower 2 (5 * 10 ^ 5 * 2 ^ d * (t + 2)) : ℕ)

end StatementData
