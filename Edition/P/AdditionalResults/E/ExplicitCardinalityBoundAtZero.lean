/- Reading edition
Converts a finite set to a finset to establish the zero parameter cardinality bound with
base 2(N + 1)(D + 1) and exponent (N + 1)N.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.R.ResultantPointCounting
set_option autoImplicit false

theorem CanonicalHeights2.P.explicit_cardinality_bound_at_zero : CanonicalHeights2.FiniteDegreeClosureCardBound := by
  intro ι Z _ x β e K ne inj cut cl f
  lift K to Finset Z using f
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.2 (CanonicalHeights2.P.ResultantPointCounting.card_le_of_nonzero_coordinates x β e K inj cut (fun _ h => cl h) ne)
