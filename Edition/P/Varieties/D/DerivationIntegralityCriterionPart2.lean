/- Reading edition
Derives the integrality statement for scaled Jacobian powers over finitely generated
subalgebras from the imported assumptions, the frame axioms and place extension.
-/

import P.Varieties.J.JacobianValuationBounds
import P.Varieties.V.ValuationIntegralityCriterion
set_option autoImplicit false

namespace ProjectiveVarieties2.K
theorem bounds_of_smooth_form_witness : ImportedAssumptions → DerivationIntegrality5 → CompatiblePlaceExtension → ChartEnergyDeterminantBound := fun o _ _ => JacobianValuationBounds2.chartDeterminantBound_of_finite_bad_places o fun _ _ _ _ _ _ _ _ h => B.OrbitDistance.fin h
end ProjectiveVarieties2.K
