/- Reading edition
Defines a quadruple exponential abc bound and a triple exponential height conductor bound
with explicit dependence on degree and reciprocal error parameters.
-/

module
public import P.AdditionalResults.E.ExplicitAbcTowerBounds

@[expose] public section

namespace StatementData

def AbcQuadrupleTower : Prop := ∀ n : ℕ, AbcInequalityAt (1 / (n + 1)) (expTower 4 (2 * 10 ^ 5 * (n + 2)) : ℕ)

def HeightConductorTripleTower : Prop := ∀ d t : ℕ, FieldInequalityAt d (1 / (t + 1)) (expTower 3 (10 ^ 5 * 2 ^ d * (t + 2)) : ℕ)

end StatementData
