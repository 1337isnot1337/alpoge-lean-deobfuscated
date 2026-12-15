/- Reading edition
P.M68909 · What does the gap (3/4)ᵏ say about the division of 3ᵏ by 2ᵏ?

Write 3ᵏ = 2ᵏ q + r with 0 ≤ r < 2ᵏ. The conclusion is r + q < 2ᵏ for all k ≥ k₀, where k₀ is
the threshold in the hypothesis: |(3/2)ᵏ − m| > (3/4)ᵏ for every k ≥ k₀ and every integer m.
P.M23335 supplies this hypothesis from the abc bound.

Here q is the integer part of (3/2)ᵏ, and the proof looks at the next integer q + 1. Its
distance to (3/2)ᵏ is exactly (2ᵏ − r) / 2ᵏ. Suppose r + q ≥ 2ᵏ. Then 2ᵏ − r ≤ q ≤ (3/2)ᵏ, and
the distance is at most
  (3/2)ᵏ / 2ᵏ = (3/4)ᵏ
(source lines 11–25). This contradicts the hypothesis at m = q + 1 (lines 26–29). So 3/4 is
the quotient of 3/2 by 2. The proof uses the hypothesis only for this one integer.

For k = 4 we have 81 = 16 · 5 + 1 and r + q = 6 < 16. For k = 1 we have 3 = 2 · 1 + 1 and
r + q = 2, so the strict inequality fails there.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

theorem eventual_bound_of_power_div_mod : ThreePowerRemainderOfThreeHalvesGap := by
  rintro ⟨k₀, hk₀⟩
  refine ⟨k₀, fun k hk => ?_⟩
  by_contra! hle
  have hDivMod : 2 ^ k * (3 ^ k / 2 ^ k) + 3 ^ k % 2 ^ k = 3 ^ k := Nat.div_add_mod _ _
  have hModLt : 3 ^ k % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  set q := 3 ^ k / 2 ^ k
  set r := 3 ^ k % 2 ^ k
  have hDivReal : (2 : ℝ) ^ k * q + r = 3 ^ k := by exact_mod_cast hDivMod
  have hRLt : (r : ℝ) < 2 ^ k := by exact_mod_cast hModLt
  have hTwoPowLe : (2 : ℝ) ^ k ≤ r + q := by exact_mod_cast hle
  have ht : (0 : ℝ) < 2 ^ k := by positivity
  have hx : ((3 : ℝ) / 2) ^ k * 2 ^ k = 3 ^ k := by rw [← mul_pow]; norm_num
  have hy : ((3 : ℝ) / 4) ^ k * 2 ^ k = (3 / 2) ^ k := by rw [← mul_pow]; norm_num
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hq : (q : ℝ) ≤ (3 / 2) ^ k := by nlinarith
  have hlt : ((3 : ℝ) / 2) ^ k < q + 1 := by nlinarith
  have hQBound : (q + 1 : ℝ) - (3 / 2) ^ k ≤ (3 / 4) ^ k := by nlinarith
  have := hk₀ k hk (q + 1)
  rw [abs_of_neg (by push_cast; linarith)] at this
  push_cast at this
  linarith

end ArithmeticResults
