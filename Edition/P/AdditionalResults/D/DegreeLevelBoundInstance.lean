/- Reading edition
Records the unconditional polynomial-in-degree level bound by feeding the established
uniform level bound over number fields into the general assembly.
-/

import Mathlib
import P.AdditionalResults.D.DegreeLevelBoundFromUniformBound
import P.AdditionalResults.U.UniformLevelBoundInstance

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C

theorem degree_level_bound_holds : ModularUnlikelyIntersections.C.DegreePolynomialLevelBound :=
  ModularUnlikelyIntersections.C.degree_level_bound_of_uniform ModularUnlikelyIntersections.G.uniform_level_bound_holds2

end ModularUnlikelyIntersections.C
