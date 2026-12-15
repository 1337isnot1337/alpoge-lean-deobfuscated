/- Reading edition
Defines a sharp inequality at ε = 1/(n + 1) with a triple exponential bound depending on
the degree factorial and the parameter n.
-/

import P.AdditionalResults.T.TowerBoundAbcStatementsPart2
import P.AdditionalResults.U.UniformNumberFieldAbcStatementsPart3

section

namespace StatementData

def SharpInequalityAllDegrees2 : Prop := ∀ d n : ℕ,
  SharpInequalityAt2 d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

end StatementData
