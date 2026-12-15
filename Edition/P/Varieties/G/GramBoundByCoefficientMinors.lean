/- Reading edition
Combines the form laws, Gram determinant estimates, analytic arcs and coefficient
derivative expansions to bound energy by coefficient minors, via a stabilizer finiteness
reduction applied to the action and coefficient maps.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.G.GramMinorStabilizerBound

namespace ProjectiveVarieties2

theorem gram_estimate_of_form_laws : FormLaws → SmoothHypersurfaces2.GramDeterminantEstimates → AnalyticArcThroughPoint → DerivativeOfSpecialization → EnergyCoefficientMinorBound := fun k => MainProof9.energyCoefficientMinorBound_of_inputs k.linearSubst4 k.components3

end ProjectiveVarieties2
