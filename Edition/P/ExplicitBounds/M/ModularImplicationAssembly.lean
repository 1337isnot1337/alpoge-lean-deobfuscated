/- Reading edition
Obtains one top level implication by directly composing two previously established
intermediate results, with no additional argument beyond function application.
-/

import P.ExplicitBounds.W.WittCoordinateDiagonalDerivative
import P.ExplicitBounds.W.WittIdealMultiplierDescent
import P.ExplicitBounds.R.RegularWittCoordinateIdealMembership

section

namespace ArithBounds.ProjectiveEstimates.OrderedLevels

theorem derived_implication_holds : genericLiftingFromRegularLifting :=
  regular_witt_ideal_membership witt_coordinate_diagonal_derivative witt_ideal_multiplier_descent

end ArithBounds.ProjectiveEstimates.OrderedLevels
