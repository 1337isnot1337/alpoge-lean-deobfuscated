/- Reading edition
Obtains a stated property directly from the rigidity lemma that a finite-order field
automorphism acting trivially modulo the maximal ideal of a suitable valuation ring is the
identity.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.F.FiniteOrderAutomorphismRigidity

namespace ProjectiveVarieties2.D

theorem automorphism_trivial_of_inputs : GeometricHypotheses → inertiaAutomorphismTrivial := fun _ _ _ _ _ _ => Construction18.eq_one_of_inertia_finite_order

end ProjectiveVarieties2.D
