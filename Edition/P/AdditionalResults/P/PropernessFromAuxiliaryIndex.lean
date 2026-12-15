/- Reading edition
Extracts witnesses from the specification of the first auxiliary index to establish the
required projective variety properness condition.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.H.HomogeneousIntegralCoordinates

set_option autoImplicit false
theorem ProjectiveVarieties2.D.proper_of_first_aux_index : ProjectiveVarieties2.D.CoreHypotheses → ProjectiveVarieties2.D.SmoothOrbitRelationClosed := fun _ _ _ _ _ _ _ φ _ n => (ProjectiveVarieties2.D.SpanReduction.spec φ n).elim fun _ h => ⟨_, _, h⟩
