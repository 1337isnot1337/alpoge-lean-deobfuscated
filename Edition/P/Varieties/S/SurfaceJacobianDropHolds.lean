/- Reading edition
Derives the strict Jacobian valuation drop on surfaces by applying the dedicated surface
lemma to the analytic frame coordinates and weight zero quotient inputs.
-/

import P.Varieties.H.HeightIngredientInterfaces
import P.Varieties.J.JacobianDropOnSurfaces
set_option autoImplicit false
namespace ProjectiveVarieties2.G

theorem jacobian_strict_drop : GeometricInputs → SurfaceJacobianStrictDrop := fun o _ _ _ _ _ _ O z w u D f hfSpec un hu =>
  JacobianDropOnSurfaces.jacobian_valuation_strict_drop o.left_supplement_of_base o.shiftDerivation O z w u D f hfSpec un hu

end ProjectiveVarieties2.G
