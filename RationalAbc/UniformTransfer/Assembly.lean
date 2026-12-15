import RationalAbc.UniformTransfer.InputBounds
import RationalAbc.UniformTransfer.PointAdmissible
import RationalAbc.UniformTransfer.Relations

/-!
# The pointwise transfer from its remaining estimates

The bounds for the preliminary data, the admissible exponents at the
extended point and the extended relations are proved. The descent of
vanishing through the filtration remains explicit.
-/

namespace RationalAbcReading.UniformTransfer

-- Project 11 · P.M00169 · lines 23–49 · adapted
-- Supply P.M14996 lines 100–206, P.M65297 lines 307–333 and P.M21381 lines 272–286.
theorem pointwise_transfer_of_descent (transfer : VanishingTransfer) : PointwiseTransfer :=
  pointwise_transfer extended_input_bounds extended_point_admissible extended_relations_vanish transfer

end RationalAbcReading.UniformTransfer
