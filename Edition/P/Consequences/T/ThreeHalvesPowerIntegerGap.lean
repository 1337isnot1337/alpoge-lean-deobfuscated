/- Reading edition
P.M23335 · Why does (3/2)ᵏ stay more than (3/4)ᵏ away from every integer?

This is proved for all large k. The hypothesis is the bound of P.M84047 at ε = 1/4 with some
K > 0. For a = 3, b = 2 and T = |(3/2)ᵏ − q| it says
  3^(−k/4) / (K · 12^(5/4)) ≤ T^(5/4).
The fourth power removes the fractional exponents: 3^(−k) ≤ K⁴ 12⁵ T⁵.

Now suppose T ≤ (3/4)ᵏ for some integer q (source lines 15–25). Then
1 ≤ K⁴ 12⁵ (3 · (3/4)⁵)ᵏ, and 3 · (3/4)⁵ = 729/1024 is less than 1. So the assumption gives
  (1024/729)ᵏ ≤ K⁴ 12⁵
(lines 26–33), which is false for large k. In other words, abc at ε = 1/4 keeps T above a
constant times 3^(−k/5), and 3^(−1/5) ≈ 0.803 is larger than 3/4.

The first theorem states the condition on k explicitly: k ≥ 1 and K⁴ 12⁵ < (1024/729)ᵏ. With
K = 1 the second inequality would hold from k = 37 on. P.M75014 uses this version for its
bound with an explicit K. The second theorem only needs that some k₀ satisfies the condition.
It takes k₀ + 1 as the threshold, which also gives k ≥ 1 (lines 35–39). The threshold does not
depend on q.

The number 3/4 is the one needed for the remainder of 3ᵏ modulo 2ᵏ, see P.M68909.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

private theorem rpow_pow_four {y : ℝ} (hy : 0 ≤ y) (e : ℝ) : (y ^ e) ^ 4 = y ^ (4 * e) := by
  rw [← Real.rpow_mul_natCast hy, mul_comm]; norm_num

theorem three_halves_gap_of_exp_bound {K : ℝ} (hK : 0 < K)
    (hM : RationalPowerIntegerGapAt (1 / 4) K) {k : ℕ} (hk : 1 ≤ k)
    (hIneq8 : K ^ 4 * 12 ^ 5 < (1024 / 729) ^ k) (q : ℤ) :
    ((3 : ℝ) / 4) ^ k < |((3 : ℝ) / 2) ^ k - q| := by
  refine lt_of_not_ge fun hle => ?_
  have h := hM 3 2 k q le_rfl (by norm_num) (by norm_num) hk
  push_cast at h
  have hx := abs_nonneg (((3 : ℝ) / 2) ^ k - q)
  have h4 := pow_le_pow_left₀ (by positivity)
    (h.trans (Real.rpow_le_rpow hx hle (by norm_num))) 4
  rw [div_pow, mul_pow, rpow_pow_four (by positivity), rpow_pow_four (by positivity),
    rpow_pow_four (by positivity), show (4 : ℝ) * -(k * (1 / 4)) = -k by ring,
    show (4 : ℝ) * (1 + 1 / 4) = (5 : ℕ) by norm_num, Real.rpow_neg (by norm_num)] at h4
  simp only [Real.rpow_natCast] at h4
  rw [div_le_iff₀ (by positivity), inv_le_iff_one_le_mul₀ (by positivity)] at h4
  have hPowIdentity : ((1024 : ℝ) / 729) ^ k * (((3 : ℝ) / 4) ^ k) ^ 5 * 3 ^ k = 1 := by
    rw [← pow_mul, mul_comm k 5, pow_mul, ← mul_pow, ← mul_pow]; norm_num
  refine hIneq8.not_ge ?_
  calc ((1024 : ℝ) / 729) ^ k = (1024 / 729) ^ k * 1 := (mul_one _).symm
    _ ≤ (1024 / 729) ^ k * (((3 / 4) ^ k) ^ 5 * (K ^ 4 * (2 * 3 * 2) ^ 5) * 3 ^ k) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = K ^ 4 * 12 ^ 5 * ((1024 / 729) ^ k * ((3 / 4) ^ k) ^ 5 * 3 ^ k) := by ring
    _ = K ^ 4 * 12 ^ 5 := by rw [hPowIdentity, mul_one]

theorem three_halves_gap_of_rational_power_gap : ThreeHalvesGapOfRationalPowerGap := by
  rintro ⟨K, hK, hM⟩
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (K ^ 4 * 12 ^ 5) (by norm_num : (1 : ℝ) < 1024 / 729)
  exact ⟨k₀ + 1, fun k hk => three_halves_gap_of_exp_bound hK hM (by omega)
    (hk₀.trans_le (pow_le_pow_right₀ (by norm_num) (by omega)))⟩

end ArithmeticResults
