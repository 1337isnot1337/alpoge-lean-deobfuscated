/- Reading edition
Obtains a small valuation bound for derivative data over valuation subrings directly from
the supporting conditions applied to the lattice input of the foundations.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.S.SupportingSmallValuationLemmas
set_option autoImplicit false

namespace ProjectiveVarieties2.B

theorem small_valuation_bound_of_lattice : ImportedFoundations → MultilinearIntegrality := fun o => jacobian_encoding.small o.latticeInput

end ProjectiveVarieties2.B
