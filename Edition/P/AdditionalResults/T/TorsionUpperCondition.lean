/- Reading edition
Derives the upper torsion condition by applying an existing group result to the underlying
group and simplifying the spectrum map.
-/

import P.AdditionalResults.T.TorsionParametrizationReductions
import P.AdditionalResults.G.GroupObjectHomFromPointMaps

set_option autoImplicit false

theorem TorsionPoints2.P.up : TorsionPoints2.BaseChangeEquivalenceExists := fun _ _ A _ => TorsionPoints2.P.GeometricPointMaps.up _ (by simp [NumberFieldHeights4.specMap2]) A.toGrp
