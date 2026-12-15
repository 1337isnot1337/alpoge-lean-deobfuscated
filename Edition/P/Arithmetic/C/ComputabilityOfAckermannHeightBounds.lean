/- Reading edition
Proves computability of the bound given by the Ackermann function at 12 and g + 5, its
composition with addition, and two derived bounds.
-/

import P.Arithmetic.A.AckermannExplicitHeightBound
import P.Arithmetic.C.ComputableLiftedBounds

namespace ArithmeticCore.EffectiveHeights

open WeightedCopyFamily.LiftComputability

theorem computable_ack_height_bound : Computable ackermannGrowth :=
  (computable₂_ack.comp (Computable.const 12)
    (computable_add2 Computable.id (Computable.const 5))).of_eq fun _ => rfl

theorem computable_ack_height_bound_on_sum : Computable₂ fun g d : ℕ => ackermannGrowth (g + d) :=
  (computable_ack_height_bound.comp
    (Primrec.nat_add.to_comp : Computable₂ fun a b : ℕ => a + b)).of_eq fun _ => rfl

theorem computable_scaled_height_bound2 : Computable heightSlope :=
  (computable_mul2 Computable.id (computable_lifted_bound computable_ack_height_bound)).of_eq fun _ => rfl

theorem computable_scaled_degree_bound : Computable₂ heightOffset :=
  (computable_mul2 Computable.fst
    ((computable_lift computable_ack_height_bound computable_ack_height_bound_on_sum).comp
      Computable.fst Computable.snd)).of_eq fun _ => rfl

end ArithmeticCore.EffectiveHeights
