/- Reading edition
Uses the growth hypothesis to compare iteration counts zero and 9³ at the same initial
argument.
-/

import P.Arithmetic.R.RecursiveTangentDescentHeightBounds

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V.FourPointHypotheses

theorem iterate_growth_bound : ProjectiveDominationFromGrowth := by
  intro additionLawsExistIff d b
  have h := ((additionLawsExistIff d).2.2 (baseGrowth d) (additionLawsExistIff d).1).1 0 (9 ^ 3) b b (Nat.zero_le _) le_rfl
  exact h

end ArithmeticCore.FixedDegree2
