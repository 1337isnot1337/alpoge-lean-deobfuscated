/- Reading edition
Records that complex fixed points of Hecke correspondences of level at least two are
algebraic, deduced from Galois equivariance of modular relations.
-/

import Mathlib
import P.AdditionalResults.H.HeckeFixedPointFiniteness
import P.AdditionalResults.H.HeckeRelationGaloisEquivariance

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C

theorem modular_result : ModularUnlikelyIntersections.C.DuplicationIdentity :=
  ModularUnlikelyIntersections.C.fixed_points_algebraic_of_equivariant ModularUnlikelyIntersections.G.hecke_relation_galois_equivariant

end ModularUnlikelyIntersections.C
