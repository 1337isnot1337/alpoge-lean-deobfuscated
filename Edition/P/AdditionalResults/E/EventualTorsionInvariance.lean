/- Reading edition
Applies the established inertia theorem to obtain invariance of prime-to-p torsion for all
sufficiently large primes over number fields.
-/

import P.AdditionalResults.I.InertiaFixesPrimeToPTorsion

namespace AbelianVarietyArithmetic

theorem eventual_prime_to_p_invariance : EventualPrimeToPTorsionInvariance := by
  exact TorsionInertia.eventually_inertia_fixes_torsion

end AbelianVarietyArithmetic
