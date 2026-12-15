/- Reading edition
Deduces that every point of the upper half plane lies in the closure of the coordinate
images of compatible lifts, using swapped interval data.
-/

import Mathlib
import P.AdditionalResults.C.ClassCoordinateClosureDensity
import P.AdditionalResults.S.SectorCoverAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I

theorem class_coordinates_dense : ModularUnlikelyIntersections.I.GrowthCoordinateDensity :=
  ModularUnlikelyIntersections.I.class_coordinates_dense_of_swap ModularUnlikelyIntersections.P.punctured_neighborhood_parametrization

end ModularUnlikelyIntersections.I
