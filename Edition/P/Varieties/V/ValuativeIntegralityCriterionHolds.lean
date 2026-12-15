/- Reading edition
Derives the valuative integrality criterion for subalgebras dominated by a valuation ring
from the corresponding finite-coordinate lemma on integrality via valuations.
-/

import P.Varieties.H.HeightIngredientInterfaces
import P.Varieties.I.IntegralityViaValuationRings
set_option autoImplicit false
namespace ProjectiveVarieties2.G

theorem integrality_criterion_holds : GeometricInputs → ValuativeIntegralityCriterion := fun _ _ _ _ _ _ _ B _ O y dom hInDom hy H => IntegralityViaValuations.fin B O y dom hInDom hy H

end ProjectiveVarieties2.G
