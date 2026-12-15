/- Reading edition
Shows that the matrix substitution action on multihomogeneous forms satisfies its laws,
including identity, composition, scalar compatibility and derivation rules, by reusing a
general statement from the étale specialization development.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.M.MultihomogeneousLinearSubstitution

set_option autoImplicit false
namespace ProjectiveVarieties2
theorem action_laws_holds : ActionLaws := ActionLemmas2.all
end ProjectiveVarieties2
