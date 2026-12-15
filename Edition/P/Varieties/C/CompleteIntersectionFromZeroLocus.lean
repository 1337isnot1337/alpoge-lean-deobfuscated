/- Reading edition
Shows that homogeneous generators lying in an ideal and cutting out the same zero locus
form a local complete intersection with the same saturation, via a derivation criterion.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.D.DerivationDescentForPrimeIdeals

namespace ProjectiveVarieties2.D

theorem complete_intersection_of_zero_locus : CoreHypotheses → generatorsDetermineSaturation := fun o _ _ _ _ _ _ => LinearSubst.isLocalCompleteIntersection_and_saturation_eq o.sat o.gen o.field o.hCramerAux o.derive o.additionLawsExistIff

end ProjectiveVarieties2.D
