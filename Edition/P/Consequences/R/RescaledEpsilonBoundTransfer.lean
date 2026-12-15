/- Reading edition
P.M86829 · From a + b ≤ K b^(2 + ε) to a lower bound for b

The hypothesis is the bound of P.M90947, with a constant K for each ε > 0. It concerns positive
integers a, b with rad(a) = rad(a + b). The conclusion is that for each δ > 0 there is κ > 0
with κ (a + b)^(1/2 − δ) ≤ b for all these pairs.

Take ε = 4δ and put s = 2 + 4δ (source lines 10–11). Replace K by K' = max(K, 1), so that its
negative powers are defined and positive. Then a + b ≤ K' b^s, and taking s-th roots gives
K'^(−1/s) (a + b)^(1/s) ≤ b. This is the claim with κ = K'^(−1/s), once 1/s is replaced by
1/2 − δ (lines 14–27).

The replacement is allowed because a + b ≥ 1 and 1/2 − δ ≤ 1/s. The second inequality follows
from (1/2 − δ)(2 + 4δ) = 1 − 4δ² ≤ 1 (line 19), which is why 4δ is a convenient choice of ε.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

theorem bound_of_four_delta_estimate : EqualRadicalGapOfInequality := by
  intro hbound δ hδ
  obtain ⟨K, hK⟩ := hbound (4 * δ) (by positivity)
  set s : ℝ := 2 + 4 * δ with hs
  have hs0 : 0 < s := by positivity
  have hK1 : 0 < max K 1 := lt_max_of_lt_right one_pos
  refine ⟨max K 1 ^ (-(1 / s)), by positivity, fun a b ha hb hRadicalEq => ?_⟩
  have hc : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (by omega)
  have hBNonneg : (0 : ℝ) ≤ b := by positivity
  have hle : ((a + b : ℕ) : ℝ) ≤ max K 1 * (b : ℝ) ^ s :=
    (hK a b ha hb hRadicalEq).trans (by gcongr; exact le_max_left _ _)
  have hHalfSubDelta : (1 : ℝ) / 2 - δ ≤ 1 / s := (le_div_iff₀ hs0).2 (by rw [hs]; nlinarith)
  calc max K 1 ^ (-(1 / s)) * ((a + b : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - δ)
      ≤ max K 1 ^ (-(1 / s)) * (max K 1 * (b : ℝ) ^ s) ^ (1 / s) := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le hc hHalfSubDelta).trans
          (Real.rpow_le_rpow (by positivity) hle (by positivity))
    _ = b := by
      rw [Real.mul_rpow hK1.le (by positivity), ← Real.rpow_mul hBNonneg, mul_one_div_cancel hs0.ne',
        Real.rpow_one, ← mul_assoc, ← Real.rpow_add hK1, neg_add_cancel, Real.rpow_zero, one_mul]

end ArithmeticResults
