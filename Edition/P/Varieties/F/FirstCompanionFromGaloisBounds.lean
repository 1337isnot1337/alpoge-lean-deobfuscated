/- Reading edition
Derives the first companion statement from the imported foundations together with generic
point base change, generic point existence, and the Szpiro-type height inequality.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.G.GenericPointReductionMain
set_option autoImplicit false

namespace ProjectiveVarieties2.B
theorem first_companion_of_galois_bounds : ImportedFoundations → GenericPointBaseChange → GenericPointExistence → BirationalCase2.Szpiro2 → BirationalCase2.FinitenessOverClosure := fun o => GenericPointReduction.finiteness_over_closure_of_laws o.sat o.gen o.field o.saturation6 o.sizeHeightComparison
end ProjectiveVarieties2.B
