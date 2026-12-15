/- Reading edition
Combines the index weight and local height estimates with defect summability to bound
adjusted degrees, and derives filtration bounds from the interval removal identity.
-/

import P.NumberFields.S.ShearMatrixJoinMeetDegreeBound
import P.NumberFields.W.WeightedJoinDefectSummabilityPart3
import P.NumberFields.L.LocalHeightJoinMeetInequalityPart3
import P.NumberFields.I.IntervalRemovalAndAdjustedDegreeBounds
import P.NumberFields.L.LocalLipschitzBoundsCopy
import P.NumberFields.I.IntervalClipLocalHeightsCopy

namespace ArithmeticCore.NumberFields.BoxEstimates.JoinMeetEstimates

theorem adjusted_degree_join_meet_bound : ConstrainedValueJoinDefectBound :=
  adjusted_join_meet_bound_of_parts index_weight_join_meet_lower_bound summable_log_mul_local_join_defect local_height_join_meet_bound

theorem interval_removal_bounds3 : IntervalFiltrationValueBound := interval_clip_estimate_holds integral_eq_remove_interval_add_sum

end ArithmeticCore.NumberFields.BoxEstimates.JoinMeetEstimates
