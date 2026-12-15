/- Reading edition
Shows that exponentiating two by a bounded natural number increases the required tower
height by one while preserving the input shift.
-/

import P.Arithmetic.E.ExplicitNumberFieldReductionFactors
import P.Arithmetic.S.ShiftedExponentialTowerBounds

namespace ArithmeticCore.E
open HeightElimination StatementData

namespace TowerArith

variable {h y c c' a b : ℕ}

theorem ImportedBelow.exp (ha : ImportedBelow h y c a) : ImportedBelow (h + 1) y c (2 ^ a) :=
  Nat.pow_le_pow_right two_pos ha
variable (hy : 20 ≤ y) {k : ℕ} (hk : ImportedBelow h y 0 k)
include hy hk

omit hy hk

end TowerArith
open TowerArith

end ArithmeticCore.E
