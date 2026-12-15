/- Reading edition
Records that Legendre curves over number fields with non-CM j-invariant have only integer
endomorphisms, derived from Galois equivariance of modular relations.
-/

import Mathlib
import P.AdditionalResults.L.LegendreCurveJInvariantAndNonCM
import P.AdditionalResults.H.HeckeRelationGaloisEquivariance

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G

theorem non_cm_no_extra_endomorphisms : ModularUnlikelyIntersections.G.NonCMHasNoExtraEndomorphisms :=
  ModularUnlikelyIntersections.G.no_cm_statement_of_galois ModularUnlikelyIntersections.G.hecke_relation_galois_equivariant

end ModularUnlikelyIntersections.G
