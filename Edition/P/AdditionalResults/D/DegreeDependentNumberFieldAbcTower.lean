/- Reading edition
Defines a number field abc bound with error parameter 1/(n + 1) and an additive tower of
height 100(d + 1) evaluated at d + n.
-/

module
public import P.AdditionalResults.E.ExplicitAbcTowerBounds
public import P.AdditionalResults.U.UniformNumberFieldAbcStatements

@[expose] public section

namespace StatementData

def NumberFieldAbcDegreeTower : Prop := ∀ d n : ℕ, SharpInequalityAt2 d (1 / (n + 1)) (expTower (100 * (d + 1)) (d + n) : ℕ)

end StatementData
