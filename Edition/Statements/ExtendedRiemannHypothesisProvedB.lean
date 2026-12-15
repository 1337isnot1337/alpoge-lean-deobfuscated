/- Reading edition
The equality checks that the internal proposition is the published extended Riemann
hypothesis. The second declaration supplies its proof.
-/

import Statements.ExtendedRiemannHypothesis
import P.Zeta.U.UnconditionalRiemannConsequences

set_option autoImplicit false

namespace Arithmetic3

theorem eq_of_pairing_components_eq : ExtendedRiemannHypothesis.Statement = ZetaTheory.internalERH := rfl

theorem published_result : ExtendedRiemannHypothesis.Statement := ZetaTheory.Consequences.erhProof

end Arithmetic3
