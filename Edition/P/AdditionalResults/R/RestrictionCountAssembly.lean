/- Reading edition
Combines the compactness dominance, local disk count, monotonicity and union lemmas to
prove the disk and strip restriction-count bounds for linear combinations of holomorphic
functions.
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

theorem disk_restriction_count : DiskRestrictionCount := disk_restriction_of_local uniform_bound_on_compact exists_uniform_descent_bound restricts_mono_prop restricts_iUnion

theorem strip_restriction_count : StripRestrictionCount := strip_restriction_of_local exists_uniform_descent_bound uniform_dominance_on_strip

theorem main_restriction_bound : MainRestrictionBound := strip_restriction_count

end ModularUnlikelyIntersections.A
