/- Reading edition
Derives a conditional bound by comparing the explicit tower recursion at depth k with the
fourth Ackermann function at the argument increased by k.
-/

import P.SpecialPoints.A.AckermannReductionPipeline
import P.SpecialPoints.C.CoreStatementInterfaces

set_option autoImplicit false
namespace PureShimuraBounds2.U
open PureShimura2

theorem finiteIndex (h : B.ComponentBoundsTransfer) : adicIdeal := fun n L J m Λ Γ i c b p q u w V v => by
  have t : ∀ x k, GrowthBounds.slotDegree k x ≤ ack 4 (x + k) := fun x k => by
    induction k with
    | zero => exact (lt_ack_right 4 x).le
    | succ k ih =>
      have : 2 ^ GrowthBounds.slotDegree k x ≤ 2 ^ ack 4 (x + k) := Nat.pow_le_pow_right two_pos ih
      have := Nat.two_pow_pos (ack 4 (x + k))
      rw [← add_assoc, ack_succ_succ, ack_three, pow_add]
      change 2 ^ GrowthBounds.slotDegree k x ≤ 2 ^ ack 4 (x + k) * 8 - 3
      omega
  have e : ∀ {x y}, x ≤ y → GrowthBounds.E 1 x ≤ A 1 y := fun {x y} l =>
    (t x x).trans ((ack_mono_right 4 (by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 y).le)
  refine (h ⟨n, L, J, m⟩ Λ Γ i c b p q u w V v).imp_right fun k δ d => ?_
  have l := e (Nat.add_le_add_right (u (e (le_refl (δ + i)))) i)
  exact ⟨(k δ d).1, (k δ d).2.1.trans l, fun W o => ((k δ d).2.2 W o).imp fun _ ⟨⟨T, t, z⟩, s⟩ =>
    ⟨⟨T, fun f a => (t f a).imp fun _ y => ⟨y.1.trans l, y.2⟩, z⟩, s⟩⟩

end PureShimuraBounds2.U
