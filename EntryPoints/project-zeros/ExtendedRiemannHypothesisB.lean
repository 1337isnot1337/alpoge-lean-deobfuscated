import Statements.ExtendedRiemannHypothesis
import P.M80051

/-!
The equality checks that the internal proposition is the published extended Riemann hypothesis. The second declaration supplies its proof.

Source · project-zeros · Statements.ExtendedRiemannHypothesisProvedB · lines 1–12
-/

namespace ReadingEdition.ExtendedRiemannHypothesisBAdapter

open w920300 renaming
  w740790 → internalERH
open w920300.w591126 renaming
  w012975 → erhProof

set_option autoImplicit false

theorem target_eq : ExtendedRiemannHypothesis.Statement = internalERH := rfl

theorem extendedRiemannHypothesis : ExtendedRiemannHypothesis.Statement := erhProof

end ReadingEdition.ExtendedRiemannHypothesisBAdapter
