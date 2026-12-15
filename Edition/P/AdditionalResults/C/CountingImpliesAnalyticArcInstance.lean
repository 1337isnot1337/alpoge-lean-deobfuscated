/- Reading edition
Records the counting-to-analytic-arc result by combining curve geometry inputs, coordinate
independence and the bounded-pair counting estimate.
-/

import Mathlib
import P.AdditionalResults.C.CountingToAnalyticArcInterfaces
import P.AdditionalResults.C.CurveSectionsAndParametrization
import P.AdditionalResults.I.IndependenceOfCoordinatesInstance
import P.AdditionalResults.B.BoundedPairCountInstance

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.E

theorem counting_implies_arc_holds : ModularUnlikelyIntersections.CountingImpliesAnalyticArc :=
  ModularUnlikelyIntersections.E.counting_step_holds ModularUnlikelyIntersections.E.curve_geometry_inputs_hold ModularUnlikelyIntersections.E.euclidean_plane ModularUnlikelyIntersections.E.bounded_pair_count_holds

end ModularUnlikelyIntersections.E
