/- Reading edition
Bundles the index weight inequality, finiteness and logarithmic summability of join
defects, and local comparison conditions for joins and meets of generated submodules.
-/

import P.NumberFields.L.LocalJoinAndMeetDefectConditionPart3
import P.NumberFields.J.JoinDefectAndIntervalRemovalStatementsPart3

namespace ArithmeticCore.NumberFields.BoxEstimates.Box

def GeneratedSubmoduleDefectConditions : Prop := Splitting4.IndexWeightJoinMeetBound ∧ Splitting4.WeightedJoinDefectSummability ∧ JoinMeetReductionDistanceBounds

end ArithmeticCore.NumberFields.BoxEstimates.Box
