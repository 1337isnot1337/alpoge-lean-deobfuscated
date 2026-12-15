/- Reading edition
Combines regularity existence and bounded torsion exponents to show every good prime over
the special fiber of the integral model equals its saturation.
-/

import P.Varieties.S.SpecialFiberSaturatedPrime

namespace ProjectiveVarieties2.F

theorem fixed_degree_of_regularity_and_torsion : GoodReductionInputs → HomogeneousRegularityExists → BoundedTorsionExponent → GoodPrimeUniqueness := SpecialFiberSaturation.special_fiber_prime_eq_saturation

end ProjectiveVarieties2.F
