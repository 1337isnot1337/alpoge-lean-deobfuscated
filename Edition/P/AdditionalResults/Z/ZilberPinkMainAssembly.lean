/- Reading edition
Assembles previously established component results into the final statement that the
Zilber–Pink type conjecture recorded in the project holds.
-/

import Mathlib
import P.AdditionalResults.Z.ZilberPinkFromCounting
import P.AdditionalResults.C.CountingImpliesAnalyticArcInstance
import P.AdditionalResults.D.DegreeLevelBoundInstance

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.Top

theorem zilber_pink_holds : ModularUnlikelyIntersections.ZilberPinkHolds2 :=
  ModularUnlikelyIntersections.C.zilber_pink_holds_of_counting ModularUnlikelyIntersections.E.counting_implies_arc_holds ModularUnlikelyIntersections.C.degree_level_bound_holds

end ModularUnlikelyIntersections.Top
