/- Reading edition
Derives primality of saturated reductions of integral models under every residue map from
local complete intersection, splitting, fixed degree and base change stability hypotheses.
-/

import P.Varieties.S.SpecialFiberSaturatedPrime

namespace ProjectiveVarieties2.F

theorem prime_reduction_of_split_and_degree : GoodReductionInputs → IntegralModelIsLci → GoodPrimeExistence → GoodPrimeUniqueness → PrimeStableUnderBaseChange → IrreducibilityStatement := SpecialFiberSaturation.saturated_special_fiber_isPrime

end ProjectiveVarieties2.F
