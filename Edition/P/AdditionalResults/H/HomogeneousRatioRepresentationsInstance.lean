/- Reading edition
Obtains the bounded homogeneous ratio representation statement by applying a general
reduction to the proved auxiliary rational polynomial result.
-/

import Mathlib
import P.AdditionalResults.R.RationalAuxiliaryPolynomialByDivision
import P.AdditionalResults.B.BoundedIntegralEliminationRelations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X

theorem mass_defect_le_row_heights : CyclicIsogenyBounds.X.hXLe2 := CyclicIsogenyBounds.X.homogeneous_ratio_representations CyclicIsogenyBounds.E.rational_auxiliary_polynomial_holds

end CyclicIsogenyBounds.X
