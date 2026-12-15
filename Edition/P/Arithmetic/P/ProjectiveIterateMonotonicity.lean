/- Reading edition
Derives projective monotonicity from the growth hypothesis by iterating a monotone
function exactly 9³ times.
-/

import P.Arithmetic.R.RecursiveTangentDescentHeightBounds

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V.FourPointHypotheses

theorem iterate_mono : ProjectiveMonotonicityFromGrowth := by
  intro additionLawsExistIff d b b' h
  exact ((additionLawsExistIff d).1.1.iterate (9 ^ 3)) h

end ArithmeticCore.FixedDegree2
