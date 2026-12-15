/- Reading edition
Combines the assembly lemmas with the established per-prime estimates and log-norm formula
to obtain the powered relative height bound and the three triangle-type bounds for
relative heights away from a prime.
-/

import P.NumberFields.M.MeasuredSystemEstimateAssemblyPart3
import P.NumberFields.F.FrobeniusLiftIntersectionPart3
import P.NumberFields.J.JoinDefectSummabilityPart3
import P.NumberFields.W.WeightedJoinDefectSumAwayFromPrimePart3
import P.NumberFields.R.RelativeMeasureAndLocalValuationBoundPart3
import P.NumberFields.R.RelativeHeightSupEstimatePart3
import P.NumberFields.R.RelativeHeightInfEstimatePart3
import P.NumberFields.R.RelativeHeightLowerEstimatePart3
import P.NumberFields.L.LogNormPrimeExpansionPart3
import P.NumberFields.P.PoweredBoundAssemblyProofPart3
import P.NumberFields.T.TriangleBoundAssemblyProofPart3

namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open ArithmeticCore.NumberFields.BoxEstimates

theorem strict_measured_system_holds : RelativeHeightAwayBounds :=
  powered_bound_of_assembly assemble_powered_bound rel_height_le_val_mul algebra_norm_bound

theorem rel_height_triangle_bounds : RelativeHeightAwayJoinMeetBounds :=
  triangle_of_assembly assemble_triangle lift_inf_compat summable_log_mul_local_join_defect away_bound_of_summable rel_height_sup_of_summable rel_height_inf_of_summable rel_height_lower_of_summable algebra_norm_bound

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
