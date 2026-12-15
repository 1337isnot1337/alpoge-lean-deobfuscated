/- Reading edition
Specifies explicit growth functions for the constants and exponents in the two families of
number field abc height inequalities.
-/

import P.Arithmetic.P.ParametricAbcHeightBounds

namespace ArithmeticCore.Flat

def sourceSlopeTwoExplicit : Prop := sourceSlopeTwoWith (fun t => 2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)

def sourceSlopeOneExplicit : Prop :=
  sourceSlopeOneWith (fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))

end ArithmeticCore.Flat
