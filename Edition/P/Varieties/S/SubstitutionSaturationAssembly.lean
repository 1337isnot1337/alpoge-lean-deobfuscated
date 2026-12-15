/- Reading edition
Derives a further statement from the form laws and an additional input by applying a
previously proved assembly lemma to its components.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.D.DeterminantPolynomialsUnderMatrixActions

namespace ProjectiveVarieties2
theorem derivation_eq_matrix_action_of_laws : FormLaws → DeterminantRepresentation → DerivationIsMatrixAction := fun K => Wronskian2.tangent_of_laws K.subst K.sat K.linearSubst4 K.components3 K.determinantForm
end ProjectiveVarieties2
