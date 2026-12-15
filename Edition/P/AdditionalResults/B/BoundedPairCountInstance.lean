/- Reading edition
Records the subpolynomial count of points with two bounded-level modular relations,
supplied by the general pair counting step and modular and Hecke inputs.
-/

import Mathlib
import P.AdditionalResults.B.BoundedPairCountingCases
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs
import P.AdditionalResults.S.SectorCoverAssembly
import P.AdditionalResults.I.IsogenyPairCountMainBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.E

theorem bounded_pair_count_holds : ModularUnlikelyIntersections.E.BoundedPairCountBound :=
  ModularUnlikelyIntersections.E.pair_count_step_holds ModularUnlikelyIntersections.P.finite_sector_cover_holds ModularUnlikelyIntersections.J.isogeny_mobius_correspondence_spec ModularUnlikelyIntersections.J.isogeny_relation_properties_spec ModularUnlikelyIntersections.J.cm_characterizations_spec ModularUnlikelyIntersections.H.automorphism_count_holds

end ModularUnlikelyIntersections.E
