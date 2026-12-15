/- Reading edition
Obtains the stated valuation bound principle for algebraically closed fields of
characteristic zero by forwarding the given hypotheses to the main theorem about valuation
centers.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.V.ValuationRingsCenteredOnNonUnits
set_option autoImplicit false

namespace UniformBounds2.ArithmeticFrameBounds

theorem isBetweenAt_of_affine : UniformBounds2.ValuationExtensionExistence := fun _ _ _ _ _ _ _ _ _ _ _ A _ hz fg ha a0 hi => UniformBounds2.ValuationCenters.reduction_main A hz fg ha a0 hi

end UniformBounds2.ArithmeticFrameBounds
