/- Reading edition
Combines the Siegel complex structure, unit base degree, countable exceptional set and
density results to establish existence of stabilizing fields with extreme basis values.
-/

import Mathlib
import P.AdditionalResults.E.ExtremeFieldsFromLifts
import P.AdditionalResults.J.JInvariantAnalyticProperties
import P.AdditionalResults.S.SectorCoverAssembly
import P.AdditionalResults.A.AnalyticContinuationClassFacts
import P.AdditionalResults.C.ClassCoordinateDensity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I

theorem extreme_fields_exist : ModularUnlikelyIntersections.I.ExtremeFieldsExist :=
  ModularUnlikelyIntersections.I.extreme_fields_of_inputs ModularUnlikelyIntersections.J.complex_structure_of_siegel_point ModularUnlikelyIntersections.P.cusp_parametrization ModularUnlikelyIntersections.I.countable_exceptional_set ModularUnlikelyIntersections.I.class_coordinates_dense

end ModularUnlikelyIntersections.I
