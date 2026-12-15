/- Reading edition
Applies an auxiliary minimum result to obtain a dimension identity and an intersection
formula under the stated Lie subspace hypotheses.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.L.LatticeMinimaAndDeterminantBounds
set_option autoImplicit false

theorem CanonicalHeights2.P.min : CanonicalHeights2.IndependentLatticeVectorBound := fun _ M _ e s h => CanonicalHeights2.P.LatticeMinima.min M e s h
