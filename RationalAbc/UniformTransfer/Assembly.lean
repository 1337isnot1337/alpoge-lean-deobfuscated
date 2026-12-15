import RationalAbc.UniformTransfer.InputBounds
import RationalAbc.UniformTransfer.PointAdmissible
import RationalAbc.UniformTransfer.Relations
import RationalAbc.UniformTransfer.Descent

/-!
# The pointwise transfer from its remaining estimates

The bounds for the preliminary data, the admissible exponents at the
extended point and the extended relations are proved. So is the
induction over the stages that descends vanishing. Two steps of that
descent remain explicit.
-/

namespace RationalAbcReading.UniformTransfer

-- Project 11 · P.M00169 · lines 23–49 · adapted
-- Supply P.M14996 lines 100–206, P.M65297 lines 307–333, P.M21381 lines 272–286
-- and P.M20350 lines 27–52. P.M39741 lines 60–73 and P.M69435 lines 158–168 remain.
theorem pointwise_transfer_of_stages (lift : StageLift) (descent : SubstitutionDescent) : PointwiseTransfer :=
  pointwise_transfer extended_input_bounds extended_point_admissible extended_relations_vanish
    (vanishing_transfer lift descent)

end RationalAbcReading.UniformTransfer
