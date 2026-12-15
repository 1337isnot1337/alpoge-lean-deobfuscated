/- Reading edition
Shows that every smooth domain over a characteristic-zero field is integrally closed,
using an auxiliary dimension lemma provided by the direction hypotheses.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.I.IntegralClosureOfSmoothAlgebras

set_option autoImplicit false
namespace ProjectiveVarieties2

theorem smooth_domain_integrally_closed : DirectionsIncluded → SmoothImpliesNormal := fun _ k B _ _ _ _ _ _ => SmoothIntegrallyClosed.isIntegrallyClosed_of_smooth k B

end ProjectiveVarieties2
