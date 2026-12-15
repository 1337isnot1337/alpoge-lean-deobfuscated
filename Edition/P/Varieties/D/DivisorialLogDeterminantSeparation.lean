/- Reading edition
Extracts the divisorial log-determinant separation property directly from the bundled
direction hypotheses by applying a previously established separation lemma.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.I.IntegralityFromDiscreteValuations

set_option autoImplicit false
namespace ProjectiveVarieties2

theorem integral_of_mem_all_dvr : DirectionsIncluded → DvrIntersectionCriterion := fun _ _ _ _ _ _ _ _ _ _ q h => DvrIntersection.mem_range_of_mem_all_dvr q h

end ProjectiveVarieties2
