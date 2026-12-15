/- Reading edition
Combines the index weight and local height estimates with defect summability to bound
adjusted degrees, and derives filtration bounds from the interval removal identity.
-/

import P.NumberFields.J.JoinMeetIndexWeightViaShear
import P.NumberFields.W.WeightedJoinDefectSummability
import P.NumberFields.L.LocalHeightJoinMeetInequality
import P.NumberFields.I.IntegerStepIntervalRemovalIntegral
import P.NumberFields.L.LocalLipschitzBoundsProof
import P.NumberFields.I.IntervalClipLocalHeights
import P.NumberFields.A.AdjustedDegreeJoinMeetAssembly

namespace ArithmeticCore.NumberFields.BoxEstimates.JoinMeetEstimates

theorem adjusted_degree_join_meet_bound : ConstrainedValueJoinDefectBound :=
  adjusted_join_meet_bound_of_parts index_weight_join_meet_lower_bound summable_log_mul_local_join_defect local_height_join_meet_bound

theorem interval_removal_bounds3 : IntervalFiltrationValueBound := interval_clip_estimate_holds integral_eq_remove_interval_add_sum

end ArithmeticCore.NumberFields.BoxEstimates.JoinMeetEstimates
