/- Reading edition
Applies a uniformity corollary to two nonsingular Weierstrass curves over a number field
for primes exceeding an explicit degree and discriminant bound.
-/

import P.Arithmetic.D.DiscriminantFullImageBoundPart2
import P.Consequences.L.LargePrimeIsogenyCriteriaAssemblyPart2

theorem large_prime_weierstrass_uniformity : LargePrimeTorsionMapCriterion :=
  ArithmeticCore.EllipticCurves.UniformityBounds.abc_input_consequence ArithmeticResults.isogeny_of_large_prime_condition
