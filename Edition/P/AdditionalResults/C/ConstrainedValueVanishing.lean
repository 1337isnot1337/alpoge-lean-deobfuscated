/- Reading edition
Derives vanishing of the constrained value along the reference branch from the periodic
bounded expansion result.
-/

import Mathlib
import P.AdditionalResults.C.ConstrainedValueVanishingViaQExpansion
import P.AdditionalResults.P.PeriodicBoundedQExpansion

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I

theorem constrained_value_vanishes : ModularUnlikelyIntersections.I.LinearDependence := VanishingViaDecay.constrained_value_vanishes_of_q_expansion periodic_q_expansion_exists

end ModularUnlikelyIntersections.I
