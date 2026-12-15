/- Reading edition
Derives code size bounds from the group action laws on forms together with valuation
integrality criteria, by applying a previously established reduction lemma.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.H.HeightBoundsForPolynomialValues

namespace ProjectiveVarieties2

theorem foundational_bounds_of_action_laws : ActionLaws → SmoothHypersurfaces2.ValuationIntegralityCriteria → FoundationalBounds := fun m _ => HeightBoundsForPolynomialValues.codeSize_bounds m

end ProjectiveVarieties2
