/- Reading edition
Proves that tangent vectors to all polynomial relations of field generators extend to a
derivation of the generated field.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.D.DerivationsFromTangentVectors

set_option autoImplicit false

namespace ProjectiveVarieties2

theorem derivation_extension_criterion2 : DerivationExtensionCriterion := fun _ _ _ _ _ _ x w => AuxInequalities.exists_derivation_of_compatible x w

end ProjectiveVarieties2
