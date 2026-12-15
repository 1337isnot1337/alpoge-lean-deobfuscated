/- Reading edition
Combines Jacobian nonvanishing, prime ideal selection, and lifting through a prime
quotient to lift regular polynomial systems while preserving independent coordinates.
-/

import P.ExplicitBounds.R.RegularSystemsAndExtensionReductions
import P.ExplicitBounds.R.RegularJacobianNonvanishing
import P.ExplicitBounds.P.PrimeSelectionByJacobianLocalization
import P.ExplicitBounds.L.LocalPointFromPrimeQuotient
import P.ExplicitBounds.R.RegularLiftFromPrimeLifting

section

noncomputable section
namespace ArithBounds.DifferentialSpecialization.RationalExtensions
open DifferentialSpecialization.StripLift

theorem regular_system_lift : RegularSystemLift :=
  regular_lift_of_prime_lifting regular_jacobian_nonvanishing exists_prime_preserving_free_vars prime_quotient_point_lift

end ArithBounds.DifferentialSpecialization.RationalExtensions
