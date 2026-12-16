/- Reading edition
Combines the core double-root bound with the reduction lemma to derive the final statement
from the derivation hypothesis and the column integrality hypothesis.
-/

import P.AdditionalResults.C.CoreBoundForPrimitiveParametrizations
import P.AdditionalResults.S.SingularPointCountingOnRationalCurves
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.IntersectionCountBound
open MvPolynomial BoundContext ArithmeticBackground SupplementaryConditions.TraceForms
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

theorem core_reduction_main : CountBoundFromDerivationHeight := fun hV hDistinct => reduction_of_core_bound fun _ _ _ hp hm => core_of_pairConsistencyIndicator_of_tendsto hV hDistinct hp hm

end
end SupplementaryConditions.IntersectionCountBound
