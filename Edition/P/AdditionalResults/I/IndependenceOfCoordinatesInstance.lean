/- Reading edition
Records that coordinates outside degenerate positions are independent on every
parametrizing piece of a curve, from analytic uniformization and finiteness of curve
sections.
-/

import Mathlib
import P.AdditionalResults.C.CellCoordinateIndependence
import P.AdditionalResults.A.AnalyticUniformizationTheorem
import P.AdditionalResults.C.CurveSectionsAndParametrization

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.E

theorem euclidean_plane : ModularUnlikelyIntersections.E.EuclideanPlane :=
  ModularUnlikelyIntersections.E.independence_of_inputs ModularUnlikelyIntersections.I.analytic_uniformization3 ModularUnlikelyIntersections.E.nullstellensatz_points

end ModularUnlikelyIntersections.E
