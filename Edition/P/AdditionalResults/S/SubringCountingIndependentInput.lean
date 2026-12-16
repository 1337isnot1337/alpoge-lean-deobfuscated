/- Reading edition
Combines a lower bound and a second subring counting result to establish the left
independent input under the supplied hypothesis.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.C.CountingSubgroupPointsModN
set_option autoImplicit false

theorem CanonicalHeights2.P.small_point_gap_and_counting_of_quadratic_height_laws (ql : CanonicalHeights2.QuadraticHeightLaws) : CanonicalHeights2.SmallPointGapAndCounting := fun T _ q _ p h =>
  ⟨CanonicalHeights2.P.SubringCounting.low p.1 (ql T q p).1 h, CanonicalHeights2.P.SubringCounting.encard_subgroup_sublevel_le_of_rank_le p.1 (ql T q p).1 h p.2 (ql T q p).2.1⟩
