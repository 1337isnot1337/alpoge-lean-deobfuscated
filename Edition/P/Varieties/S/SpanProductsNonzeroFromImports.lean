/- Reading edition
Derives the nonvanishing of spanned products with archimedean comparison bounds directly
from an imported affine cover sections lemma.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.V.ValuativeToArchimedeanBounds

set_option autoImplicit false
namespace ProjectiveVarieties2.B
theorem span_products_nonzero_of_imports : ImportedFoundations → ArchimedeanBoundFromValuations := fun _ _ _ _ _ _ _ _ _ _ _ y f g H => Elimination5.archimedean_bound_of_valuative_domination y f g H
end ProjectiveVarieties2.B
