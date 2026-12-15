/- Reading edition
Derives the constant-field statement from saturation and field extension laws via a
previously proved lemma.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.P.ProjectiveRatioIntegrality

namespace ProjectiveVarieties2
theorem ratio_constant_of_equation_laws : EquationLaws → RatioConstantCriterion := fun k => LocalReduction3.holds_of_laws k.sat k.field
end ProjectiveVarieties2
