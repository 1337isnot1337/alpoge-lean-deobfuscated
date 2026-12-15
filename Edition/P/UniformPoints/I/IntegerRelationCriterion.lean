/- Reading edition
Specializes the logarithmic derivative relation theorem to obtain a nonzero integer
relation whose coefficient at a prescribed index vanishes.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.D.DerivationConstantsAndIntegerRelations
set_option autoImplicit false

namespace UniformPoints2.LogDerivativeRelations.C
theorem exists_integer_log_deriv_relation (left_supplement_of_base : UniformBounds2.AnalyticFrameCoordinates) : UniformPoints2.C.IntegralLogDerivativeRelation := integer_relation_of_log_deriv_trdeg left_supplement_of_base
end UniformPoints2.LogDerivativeRelations.C
