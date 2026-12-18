/- Reading edition
Combines two previously established results for the same field data to prove the upper
companion condition for torsion points.
-/

import P.AdditionalResults.T.TorsionParametrizationReductions
import P.AdditionalResults.L.LiftingComplexAutomorphismsToAlgebraicClosure

set_option autoImplicit false

theorem TorsionPoints2.P.upper_companion : TorsionPoints2.CompatibleGaloisRestrictionExists := fun _ e _ hK => ⟨TorsionPoints2.P.IsEmbeddingCompatible.r e hK, TorsionPoints2.P.IsEmbeddingCompatible.embed_restrict_apply e hK⟩
