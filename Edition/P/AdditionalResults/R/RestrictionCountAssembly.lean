/- Reading edition
Combines the local disc count with uniform Taylor dominance on compact sets and on the
strip. Monotonicity and the union bound give the disc and strip counts. The strip count
is the main restriction bound.
-/

import Mathlib
import P.AdditionalResults.D.DiskRestrictionAssembly
import P.AdditionalResults.S.StripRestrictionAssembly
import P.AdditionalResults.U.UniformTaylorDominanceByCompactness
import P.AdditionalResults.L.LocalDiskRestrictionBound
import P.AdditionalResults.U.UniformDominanceOnStrip
import P.AdditionalResults.R.RestrictionCoverCombinators

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A

theorem disk_restriction_count : DiskRestrictionCount := disk_restriction_of_local uniform_bound_on_compact local_restriction_count restricts_mono_prop restricts_iUnion

theorem strip_restriction_count : StripRestrictionCount := strip_restriction_of_local local_restriction_count uniform_dominance_on_strip

theorem main_restriction_bound : MainRestrictionBound := strip_restriction_count

end ModularUnlikelyIntersections.A
