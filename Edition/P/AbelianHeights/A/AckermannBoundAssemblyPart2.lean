/- Reading edition
Combines polynomial bounds on least common multiples and products with Ackermann estimates
to show a composite tower bound is dominated by an Ackermann-style function.
-/

import P.AbelianHeights.A.AckermannBoundStatementsPart2

namespace ArithmeticCore.AbelianHeights2

open FaltingsHeightBounds

private theorem lcm_le_mul (a b : ℕ) : Nat.lcm a b ≤ a * b := by
  rcases Nat.eq_zero_or_pos (a * b) with h | h
  · rcases Nat.mul_eq_zero.mp h with rfl | rfl <;> simp
  · exact Nat.le_of_dvd h (Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a))

private theorem lcm_product_le_pow_nineteen (A b b' f n o j : ℕ) (hA : 512 ≤ A) (hb : b ≤ A)
    (hb' : b' ≤ A) (hf : f ≤ A) (hn : n ≤ A) (ho : o ≤ A) (hj : j ≤ A) :
    4 * (2 * Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1)) (Nat.lcm (2 * n) (2 * 2)))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j ≤ A ^ 19 := by
  have hmb : max b 1 ≤ A := max_le hb (by omega)
  have hMaxLe : max b' 1 ≤ A := max_le hb' (by omega)
  have hLcm : Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1)) (Nat.lcm (2 * n) (2 * 2)))
      ≤ 4 * ((f * (2 * max b 1) * (4 * max b' 1)) * (2 * n * (2 * 2))) :=
    (lcm_le_mul _ _).trans (Nat.mul_le_mul_left _ ((lcm_le_mul _ _).trans
      (Nat.mul_le_mul_left _ (lcm_le_mul _ _))))
  have hc : 100663296 ≤ A ^ 6 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hA 6)
  calc 4 * (2 * Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1))
          (Nat.lcm (2 * n) (2 * 2)))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j
      ≤ 4 * (2 * (4 * ((f * (2 * max b 1) * (4 * max b' 1)) * (2 * n * (2 * 2))))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j := by gcongr
    _ ≤ 4 * (2 * (4 * ((A * (2 * A) * (4 * A)) * (2 * A * (2 * 2))))) *
        (2 * A) * (2 * A * 4 * 12) * (4 * A * (2 * A * 4)) *
        (A * (2 * A) * (4 * A)) * A * A := by gcongr
    _ = 100663296 * A ^ 13 := by ring
    _ ≤ A ^ 6 * A ^ 13 := Nat.mul_le_mul_right _ hc
    _ = A ^ 19 := by ring

theorem ackermann_bound_assembly : CombinedAckBoundReduction := by
  intro hExpNeg hHeightPow hz hTransform hframe r k m hLower hDimBound hr hm hPointwise hIterAux g
  have hAckLe : ack 4 (g + 5) ≤ shiftedAck r g := ack_mono_left (g + 5) hr
  have hA : 512 ≤ shiftedAck r g :=
    le_trans (by norm_num)
      ((hExpNeg 0).trans ((ack_mono_right 4 (by omega : 0 + 5 ≤ g + 5)).trans hAckLe))
  calc quarticNormalizationLevel k m frameLevel reductionLevelBound
          (fun g => decayThreshold g (siegelDomainConstant g)) (fun _ => 4) (fun _ => 12) hLower hDimBound g
      ≤ shiftedAck r g ^ 19 :=
        lcm_product_le_pow_nineteen _ _ _ _ _ _ _ hA ((hz g).trans hAckLe) ((hTransform g).trans hAckLe)
          ((hframe g).trans hAckLe) (hm g) (hPointwise g) (hIterAux g)
    _ ≤ shiftedAck r g ^ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ shiftedAck (r + 15) g := hHeightPow r (g + 5) (shiftedAck r g) 5 le_rfl

end ArithmeticCore.AbelianHeights2
