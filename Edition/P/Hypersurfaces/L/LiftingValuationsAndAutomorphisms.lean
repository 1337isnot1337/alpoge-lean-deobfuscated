/- Reading edition
Lifts a valuation subring and a compatible base field automorphism to an algebraic closure
while preserving the prescribed compatibility and restriction conditions.
-/

import P.Hypersurfaces.A.ArithmeticOrbitFinitenessAssembly
import P.Hypersurfaces.I.InertiaAutomorphismLifting
set_option autoImplicit false

namespace SmoothHypersurfaces2
theorem lift_valuation_and_automorphism : InertiaLift := fun K _ _ _ _ _ _ _ _ _ _ _ hEmbed σ₀ h => DescentLift.lift K hEmbed σ₀ h
end SmoothHypersurfaces2
