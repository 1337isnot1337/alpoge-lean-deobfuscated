/- Reading edition
Supplies a supporting window weight statement and derives another intermediate statement
from adaptedness of the discriminant second factor.
-/

import P.Arithmetic.T.TransvectionFiberLawDependenciesPart2
import P.Arithmetic.I.InterlacingMassAndGenericFiberBoundsPart2

namespace ArithmeticCore.E.WindowWeightTheory.isWindowWeight.LeftEstimate
open ArithmeticCore.E.WindowWeightTheory ArithmeticCore.E.WindowWeightTheory.isWindowWeight.MassAndFiberBounds

theorem supporting_estimate_of_laws : InterlacingMassBoundsFromLaws := fun _ _ _ => interlacing_mass_difference_bounds

theorem left_estimate_of_adaptedness : FiberBoundsOfAdaptedness := fun _ _ _ hoff => generic_fiber_bounds_of_adaptedness hoff

end ArithmeticCore.E.WindowWeightTheory.isWindowWeight.LeftEstimate
