/- Reading edition
Records the uniform bound on modular relation levels over number fields, obtained by
assembling isogeny and CM discriminant estimates.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialDegreeBoundsAssembly
import P.AdditionalResults.I.IsogenyDegreeBoundAssembly
import P.AdditionalResults.C.CMDiscriminantHeightDichotomy

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G

theorem uniform_level_bound_holds2 : ModularUnlikelyIntersections.unitCombination :=
  ModularUnlikelyIntersections.G.main_statement_holds ModularUnlikelyIntersections.G.isogeny_degree_bound_statement ModularUnlikelyIntersections.G.self_isogeny_bound_holds

end ModularUnlikelyIntersections.G
