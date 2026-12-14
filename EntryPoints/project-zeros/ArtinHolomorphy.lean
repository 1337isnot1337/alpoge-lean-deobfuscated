import Statements.ArtinHolomorphy
import P.M13623

/-!
The published target is supplied directly by the theorem imported from P.M13623.

Source · project-zeros · Statements.ArtinHolomorphyProved · lines 1–4
-/

namespace ReadingEdition.ArtinHolomorphyAdapter

open w920300.v556251 renaming
  w562178 → holomorphyProof

theorem artinHolomorphy : ArtinHolomorphy.Statement := holomorphyProof

end ReadingEdition.ArtinHolomorphyAdapter
