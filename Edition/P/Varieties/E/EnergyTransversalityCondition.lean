/- Reading edition
Derives the energy condition of transversality from Gram determinant properties and a
further analytic input via a previously established lemma.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.S.SubharmonicGrowthTransfer

set_option autoImplicit false
namespace ProjectiveVarieties2

theorem derivation_bound_of_coefficients : SmoothHypersurfaces2.GramDeterminantEstimates → DerivativeOfSpecialization → EnergyConditionOfTransversality := HeightPow2.energy_condition_of_transversality

end ProjectiveVarieties2
