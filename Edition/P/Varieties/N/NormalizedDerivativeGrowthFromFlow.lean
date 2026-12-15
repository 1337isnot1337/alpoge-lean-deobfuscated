/- Reading edition
Combines a derivation flow with controlled kernel, coefficient derivative expansions along
analytic families and a metric disk bound to show normalized derivatives grow at most
polynomially in the radius.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.S.SubalgebraGradientModelBounds

set_option autoImplicit false
namespace ProjectiveVarieties2

theorem implication_of_size_bounds : SmoothHypersurfaces2.PolynomialRadiusDerivationFlow → DerivativeOfSpecialization → DiskBoundFromMetric → NormalizedDerivativeGrowthBound := SubalgebraGradientModels.bound

end ProjectiveVarieties2
