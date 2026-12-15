import RationalAbc.UniformTransfer.InputBounds
import RationalAbc.UniformTransfer.PointAdmissible
import RationalAbc.UniformTransfer.Relations
import RationalAbc.UniformTransfer.SubstitutionDescent

/-!
# The pointwise transfer from its remaining estimates

The bounds for the preliminary data, the admissible exponents at the
extended point and the extended relations are proved. So are the
induction over the stages that descends vanishing and the descent from
the substituted element. Placing the substituted element in the next
extended stage remains explicit.
-/

namespace RationalAbcReading.UniformTransfer

-- Project 11 · P.M00169 · lines 23–49 · adapted
-- Supply P.M14996 lines 100–206, P.M65297 lines 307–333, P.M21381 lines 272–286
-- P.M20350 lines 27–52 and P.M69435 lines 158–168. P.M39741 lines 60–73 remain.
theorem pointwise_transfer_of_stage_lift (lift : StageLift) : PointwiseTransfer :=
  pointwise_transfer extended_input_bounds extended_point_admissible extended_relations_vanish
    (vanishing_transfer lift substitution_descent)

end RationalAbcReading.UniformTransfer
