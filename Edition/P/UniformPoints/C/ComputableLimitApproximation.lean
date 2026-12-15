/- Reading edition
Records that every computable function admits an eventually correct primitive recursive
approximation, by appealing to the explicit construction proved elsewhere.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.UniformPoints.P.PrimitiveRecursiveApproximation

set_option autoImplicit false
namespace UniformPoints2.LangFieldBounds
theorem computable_limit_approximation : UniformPoints2.computableHasPrimrecApprox := exists_primrec_eventual_approx
end UniformPoints2.LangFieldBounds
