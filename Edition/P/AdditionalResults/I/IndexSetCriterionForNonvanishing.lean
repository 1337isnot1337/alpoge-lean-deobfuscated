/- Reading edition
Applies a reduction to a finite set of more than e admissible indices to obtain the
required bound and rule out simultaneous vanishing through index 3J.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.C.ClosedSubgroupLatticeStructure
set_option autoImplicit false

theorem CanonicalHeights2.P.bound_and_nonvanishing_of_many_indices : CanonicalHeights2.ClosedSubgroupLatticeDecomposition := fun _ _ _ _ Λ S _ h1 h2 h3 => CanonicalHeights2.P.MainReduction6.exists_rational_subspace_of_closed_subgroup Λ S h1 h2 h3
