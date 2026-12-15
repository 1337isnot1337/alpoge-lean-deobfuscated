/- Reading edition
Derives the local kernel data statement from the bundled directions structure by applying
an existing kernel construction to the supplied arguments.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.A.AbsoluteValueBoundsFromValuations

set_option autoImplicit false
namespace ProjectiveVarieties2
theorem valuation_containment_bound : DirectionsIncluded → ValuationContainmentBound := fun _ _ _ _ _ _ _ _ S T H => ValuationToAbsoluteBounds.exists_absValue_bounds_of_valuation_cover S T H
end ProjectiveVarieties2
