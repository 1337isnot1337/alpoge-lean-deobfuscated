/- Reading edition
Shows that homogeneous polynomials of the level-two theta degree separate points from the
theta image, using a preimage lemma at even level two.
-/

import P.Periods.E.ElementaryBoundFunctionsPart2
import P.Periods.H.HomogeneousEquationsForThetaImages

namespace PeriodLatticeRealization

open ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

theorem homogeneous_degree_separates_level_two : HomogeneousDegreeSeparates thetaDimensionLevelTwo := fun g => ⟨by
  unfold thetaDimensionLevelTwo
  positivity, fun _ h _ _ => exists_theta_preimage_of_equations h two_ne_zero even_two⟩

end PeriodLatticeRealization
