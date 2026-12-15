/- Reading edition
Derives the projective order condition from direction inclusion and arithmetic
computability using saturation and integrality.
-/

import P.Varieties.I.IntegralOrbitIngredientList
import P.Varieties.M.ModelIdealReductionAtUniformizer

set_option autoImplicit false

theorem ProjectiveVarieties2.W.order_of_directions_included : ProjectiveVarieties2.DirectionsIncluded → SmoothHypersurfaces2.Vojta.ArithmeticComputability2 → ProjectiveVarieties2.W.Order := fun o _ _ _ _ _ _ _ _ _ O _ _ m s => ModelReduction.exists_canonical_comap_valuationSubring o.sat O m rfl (s.integral _ _)
