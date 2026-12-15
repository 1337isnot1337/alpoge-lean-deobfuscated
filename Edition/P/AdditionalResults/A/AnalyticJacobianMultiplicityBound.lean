/- Reading edition
Bounds the sum of integrals of squared complex Jacobian determinants by the target volume
times a uniform bound on fiber cardinalities.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.A.AnalyticChangeOfVariablesVolume

set_option autoImplicit false

theorem ProjectiveVarieties2.jacobian_integral_le_of_directions : ProjectiveVarieties2.DirectionsIncluded → ProjectiveVarieties2.AreaFormulaBound := fun _ _ _ _ D u V m h hm => ProjectiveVarieties2.AnalyticChangeOfVariablesVolume.tsum_lintegral_jacobian_sq_le_mul_volume D u V m h hm
