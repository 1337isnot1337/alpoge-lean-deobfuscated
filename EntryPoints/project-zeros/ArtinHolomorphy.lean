import Statements.ArtinHolomorphy
import P.Zeta.C.ClosedArtinHolomorphy

/-!
The published target is supplied directly by the theorem imported from P.Zeta.C.ClosedArtinHolomorphy.

Source · project-zeros · Statements.ArtinHolomorphyProved · lines 1–4
-/

namespace ReadingEdition.ArtinHolomorphyAdapter

open ZetaTheory.Closed2 (holomorphyProof)

theorem artinHolomorphy : ArtinHolomorphy.Statement := holomorphyProof

end ReadingEdition.ArtinHolomorphyAdapter
