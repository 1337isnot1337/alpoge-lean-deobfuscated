import Statements.ExtendedRiemannHypothesis
import P.Zeta.U.UnconditionalRiemannConsequences

/-!
The equality checks that the internal proposition is the published extended Riemann hypothesis. The second declaration supplies its proof.

Source · project-zeros · Statements.ExtendedRiemannHypothesisProvedB · lines 1–12
-/

namespace ReadingEdition.ExtendedRiemannHypothesisBAdapter

open ZetaTheory (internalERH)
open ZetaTheory.Consequences (erhProof)

set_option autoImplicit false

theorem target_eq : ExtendedRiemannHypothesis.Statement = internalERH := rfl

theorem extendedRiemannHypothesis : ExtendedRiemannHypothesis.Statement := erhProof

end ReadingEdition.ExtendedRiemannHypothesisBAdapter
