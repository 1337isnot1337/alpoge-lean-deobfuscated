/- Reading edition
Defines when a function from ℚ to a field sends 2/m to a primitive m-th root of unity for
every m nonzero in the field.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.R.RationalThetaAxiomsAndCoords
import P.AdditionalResults.T.ThetaFunctionsWithRealCharacteristics

namespace Torsion5

open Matrix MvPolynomial Transcendence.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

def HasPrimitiveRootValues (e : ℚ → k) : Prop := ∀ m : ℕ, (m : k) ≠ 0 → IsPrimitiveRoot (e (2 / m)) m

end Torsion5
