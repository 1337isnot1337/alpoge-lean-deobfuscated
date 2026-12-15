/- Reading edition
States a height inequality over every number field degree with error parameter 1/(n+1) and
an explicit iterated exponential additive constant.
-/

module
public import P.AdditionalResults.E.ExplicitAbcTowerBounds
public import P.AdditionalResults.U.UniformNumberFieldAbcStatements

@[expose] public section

namespace StatementData

def SharpInequalityAllDegrees2 : Prop := ∀ d n : ℕ,
  SharpInequalityAt2 d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

end StatementData
