/- Reading edition
Records that every computable function on ℕ is bounded pointwise by a computable monotone
function, obtained from the main reduction of the base kernel.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.C.ComputableMonotoneMajorants
set_option autoImplicit false

namespace ProjectiveVarieties2.E

theorem exists_computable_monotone_majorant2 : DirectionsIncluded → ArithmeticToolkit → ComputableMonotoneMajorant := fun _ _ => Proof6.exists_monotone_computable_majorant

end ProjectiveVarieties2.E
