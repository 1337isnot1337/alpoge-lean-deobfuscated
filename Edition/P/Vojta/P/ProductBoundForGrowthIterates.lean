/- Reading edition
Shows that the product of two natural numbers bounded by the same growth function iterate
is bounded by the next iterate.
-/

import P.Vojta.G.GrowthIterateAndLiftBounds

section

namespace ArithmeticCore.V.Vojta
variable {G G' : ℕ → ℕ}

namespace Good

theorem val_prod_le_add (h : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤
    G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy])
      (h.mul_le_next_iterate2 (i := i) (b := b) (y := 2) le_rfl (by omega))

end Good

end ArithmeticCore.V.Vojta
