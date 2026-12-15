/- Reading edition
Assembles the pullback properties and the result that the Jacobian is never a power of an
invariant prime to obtain the Jacobian alternative statement.
-/

import P.AdditionalResults.T.TotallyInvariantPrimeForms
import P.AdditionalResults.J.JacobianNotPowerOfInvariantPrime

namespace SupplementaryConditions.TraceForms
theorem jacobian_alternative_holds : ManyBasicFromNoCubic := fun hBase ad_cube_zero_real_cast => reduction_of_no_invariant_prime_jacobian hBase (jacobian_not_invariant_prime_power hBase ad_cube_zero_real_cast)

end SupplementaryConditions.TraceForms
