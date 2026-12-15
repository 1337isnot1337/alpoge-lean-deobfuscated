import RationalAbc.UniformTransfer.InputBounds
import RationalAbc.UniformTransfer.PointAdmissible

/-!
# The pointwise transfer from its remaining estimates

The bounds for the preliminary data and the admissible exponents at the
extended point are proved. The relations and the descent of vanishing
remain explicit.
-/

namespace RationalAbcReading.UniformTransfer

-- Project 11 · P.M00169 · lines 23–49 · adapted
-- Supply P.M14996 lines 100–206 and P.M65297 lines 307–333.
theorem pointwise_transfer_of_estimates (relations : ExtendedRelationsVanish)
    (transfer : VanishingTransfer) : PointwiseTransfer :=
  pointwise_transfer extended_input_bounds extended_point_admissible relations transfer

end RationalAbcReading.UniformTransfer
