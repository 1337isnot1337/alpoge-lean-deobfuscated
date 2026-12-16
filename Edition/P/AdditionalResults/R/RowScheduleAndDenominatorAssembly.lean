/- Reading edition
Bounds the cubic row schedule by a tower function and assembles the valuation and
denominator lemmas into the bounded denominator and generation statements.
-/

import P.AdditionalResults.H.HeightDescentStepStatements
import P.AdditionalResults.V.ValuationDegreeBoundsAndTraces
set_option autoImplicit false

namespace ValuationHeights3.Approx4
attribute [local irreducible] SupplementaryConsequences.slotDegree
open SupplementaryConsequences
theorem rowSchedule_le_T (g : ℕ) : rowSchedule g ≤ T 20 g :=
  have a : ∀ {j}, Le j (T 0 g) g := Le.pairSub (self_le_T 0 g)
  boostedConfig 9 0 (Le.mul (Le.mul Le.discriminant_estimates_le_bound (Le.mul (Le.mul a a) (Le.add a Le.discriminant_estimates_le_bound))) (Le.add (Le.pow (Le.add a Le.discriminant_estimates_le_bound) a) Le.discriminant_estimates_le_bound))
theorem denominator_mul_inv_height_pow_le : AdjoinElementBoundedFraction := fun _ _ _ _ _ _ _ _ _ _ g _ _ f s a m ⟨_, p0, p1, p2⟩ => by
  obtain ⟨Q, q0, -, -, hLead, hQSpec⟩ := lead p0 p1 p2
  obtain ⟨q, r1, r2, hBound83⟩ := exists_common_denom_deg_le_for_isValuationBounded f.1 (Nat.le_of_add_left_le f.2.1) f.2.2 s (Polynomial.leadingCoeff_ne_zero.2 q0) (hLead.trans (Nat.le_mul_self g))
  obtain ⟨p, t1, t2⟩ := hBound83 a m (mul_comm a _ ▸ (hQSpec.up (Nat.le_mul_self g)).hRelation3)
  exact ⟨p, q, t1.trans (rowSchedule_le_T g), r1.trans (rowSchedule_le_T g), r2, t2⟩
theorem reg2 : CommonDenominatorBound3 := fun _ _ _ _ _ _ _ _ _ _ cr _ _ g l _ _ f f' u => by
  obtain ⟨Δ, d0, d1, d2⟩ := den ((Fintype.card_fin l).ge.trans (Nat.le_of_add_left_le f'.2.1)) f'.2.2
  obtain ⟨q, r1, r2, hBound83⟩ := exists_common_denom_deg_le_for_isValuationBounded f.1 (Nat.le_of_add_left_le f.2.1) f.2.2 u d0 d1
  exact ⟨q, le_T_of_le_T (r1.trans (rowSchedule_le_T g)), r2, fun γ m e e0 h => (hBound83 γ m (bounded_mul_of_logDerivative_det f.1 cr.dual ((map_ne_zero_iff _ f.1).2 d0) (PortIndex.right_base_of_compatible_forms d1) d2 e0 h)).imp
    fun _ p => ⟨le_T_of_le_T (p.1.trans (rowSchedule_le_T g)), p.2⟩⟩
end ValuationHeights3.Approx4
