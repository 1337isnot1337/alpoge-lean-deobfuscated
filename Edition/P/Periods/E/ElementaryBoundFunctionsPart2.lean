/- Reading edition
Defines two simple explicit natural-number bound functions, one polynomial-exponential in
the dimension at level two and one the product of a level and an exponent.
-/

import P.AdditionalResults.E.ExpandedCoreFourImportBundlePart2

namespace PeriodLatticeRealization

def thetaDimensionLevelTwo (g : ℕ) : ℕ := (g + 1) * ((g + 1) * 2 ^ 2) ^ g

def productLevel (_g N k : ℕ) : ℕ := N * k

end PeriodLatticeRealization
