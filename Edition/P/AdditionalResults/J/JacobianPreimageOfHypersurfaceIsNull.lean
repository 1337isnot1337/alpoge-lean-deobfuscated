/- Reading edition
Shows that the set of points where a map is analytic with nonsingular Jacobian yet lands
on the zero set of a nonzero polynomial has Lebesgue measure zero.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.A.AnalyticChangeOfVariablesVolume
import P.Varieties.N.NullZeroSetsOfComplexPolynomials

set_option autoImplicit false

theorem ProjectiveVarieties2.jacobian_preimage_null : ProjectiveVarieties2.DirectionsIncluded → ProjectiveVarieties2.IsNegligible := fun _ _ _ _ u Δ h => by
  simp only [ProjectiveVarieties2.AnalyticChangeOfVariablesVolume.det_matrix_of_eq_det]
  exact ProjectiveVarieties2.PolynomialZeroSetNull.null u Δ h
