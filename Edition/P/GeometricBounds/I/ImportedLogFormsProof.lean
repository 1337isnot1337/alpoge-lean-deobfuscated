/- Reading edition
Derives the logarithmic form valuation bound from cone inputs together with the addition
law existence, the L² extension estimate, and positivity.
-/

import P.GeometricBounds.M.MainPositivityAssembly
import P.GeometricBounds.I.ImportedLogFormsAssembly

namespace ArithmeticCore.MilnorWood2

theorem imported_log_forms : DerivationValuationBound := ArithmeticModel.imported_log_forms additionLawsExistIff l2_extension_estimate positivity

end ArithmeticCore.MilnorWood2
