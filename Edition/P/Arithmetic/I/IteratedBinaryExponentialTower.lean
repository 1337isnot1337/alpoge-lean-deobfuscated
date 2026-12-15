/- Reading edition
Defines a tower recursively by starting at n and raising two to the preceding value at
each successive level.
-/

import Mathlib

namespace ArithmeticCore.E.AdmissibleBounds

def expTower : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => 2 ^ expTower m n

end ArithmeticCore.E.AdmissibleBounds
