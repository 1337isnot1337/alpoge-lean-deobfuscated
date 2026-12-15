/- Reading edition
Derives the logarithmic tensor inversion bound from the logarithmic derivative descent
statement by applying an imported supporting lemma.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.S.SupportingSmallValuationLemmas
set_option autoImplicit false

namespace ProjectiveVarieties2.B

theorem log_tensor_inversion_of_descent : ImportedFoundations → LogDerivativeAdjoinDescent → LogTensorInversionBound := fun o => jacobian_encoding.logTensorInversionBound_of_criteria o.latticeInput

end ProjectiveVarieties2.B
