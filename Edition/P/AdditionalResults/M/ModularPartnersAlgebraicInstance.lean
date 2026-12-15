/- Reading edition
Records that whenever two complex numbers are modularly related, algebraicity of the first
forces algebraicity of the second, using Galois equivariance and translation
automorphisms.
-/

import Mathlib
import P.AdditionalResults.M.ModularRelationFieldInputs
import P.AdditionalResults.H.HeckeRelationGaloisEquivariance
import P.AdditionalResults.C.ComplexFieldAutomorphisms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C

theorem modular_relation_preserves_algebraic : ModularUnlikelyIntersections.C.ModularRelationPreservesAlgebraic :=
  ModularUnlikelyIntersections.C.modular_relation_algebraic_of_galois ModularUnlikelyIntersections.G.hecke_relation_galois_equivariant ModularUnlikelyIntersections.C.exists_galois_enclosure_with_lifts

end ModularUnlikelyIntersections.C
