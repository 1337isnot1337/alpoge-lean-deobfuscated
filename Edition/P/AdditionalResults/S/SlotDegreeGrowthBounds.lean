/- Reading edition
Proves monotonicity and lower bounds for slot degrees together with estimates controlling
iterated exponentiation, factorials, composition, and Ackermann function growth.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.T.TowerAckermannBounds
set_option autoImplicit false

open CanonicalHeights2.P.TowerBounds2 in
theorem CanonicalHeights2.P.slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds := by
  unfold CanonicalHeights2.TowerGrowthBounds CanonicalHeights2.slotDegree
  exact ⟨fun _ _ _ _ a b => mono (by omega) (by omega), fun _ _ => le _ _, fun _ _ _ h => tower_factorial_le_iterate_two_pow h (by omega), fun _ _ _ => composeLeft _ _ (by omega),
    fun _ a _ p => iterate_two_pow_le_ack_five (by omega) p, fun j R a b => ⟨ack_triple_le_ack_succ j R, iterate_two_pow_ack_iterate_le_ack_succ (by omega) a b⟩⟩
