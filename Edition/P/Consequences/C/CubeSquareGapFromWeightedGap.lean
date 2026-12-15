/- Reading edition
P.M13916 · Where does the exponent 1/2 in the gap between x³ and y² come from?

Assume the weighted gap of P.M21766 for every ε > 0, with some constant K for each ε. The
result is |x³ − y²| ≥ c |x|^(1/2 − δ) whenever x³ ≠ y², with c > 0 depending only on δ. The
proof takes A = B = 1, m = 3 and n = 2. Let t = |x³ − y²|.

The exponent there is e = 1 − (1 + ε)(1/3 + 1/2) = 1/6 − 5ε/6. If e ≥ 0, then |x|³ ≤ M gives
|x|^(3e) ≤ M^e ≤ K t^(1 + ε) (source lines 50–57). Here 3e = 1/2 − 5ε/2. For small ε this is
close to 1/2, which is where the exponent in the result comes from.

Choice of ε (lines 13–16 and 58–59). The bound is compared with the (1 + ε)-th power of the
claim, so we need (1/2 − δ)(1 + ε) ≤ 1/2 − 5ε/2. This is the same as 3ε ≤ δ + δε, and
ε ≤ δ/3 is enough. The second condition ε ≤ 1/5 says exactly that e ≥ 0. For δ = 1/10 the
choice is ε = 1/30, and the two exponents are 31/75 and 5/12.

Choice of c (lines 17–21 and 61–72). Take c = 1/max(K, 1). Then c ≤ 1 gives c^(1 + ε) ≤ c, and
cK ≤ 1. So (c |x|^(1/2 − δ))^(1 + ε) ≤ c |x|^(3e) ≤ cK t^(1 + ε) ≤ t^(1 + ε), and the root can
be taken.

The weighted gap requires x and y to be nonzero, so the two other cases are direct. For x = 0
the left side is at most 1 and t ≥ 1 (lines 27–31). For y = 0 we have t = |x|³ with |x| ≥ 1,
and 1/2 − δ ≤ 3 (lines 35–42).
-/

module

public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem cube_square_gap_of_weighted_power_gap : CubeSquareGapOfWeightedPowerGap := by
  intro hB δ hδ
  set ε : ℝ := min (δ / 3) (1 / 5)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεδ : ε ≤ δ / 3 := min_le_left _ _
  have hEpsLe : ε ≤ 1 / 5 := min_le_right _ _
  obtain ⟨K, hK⟩ := hB ε hε
  have hM : 0 < max K 1 := lt_max_of_lt_right one_pos
  set c : ℝ := (max K 1)⁻¹
  have hc0 : 0 < c := inv_pos.mpr hM
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (le_max_right _ _)
  refine ⟨c, hc0, fun x y hxy => ?_⟩
  have hk : x ^ 3 - y ^ 2 ≠ 0 := sub_ne_zero.mpr hxy
  have hDiffAbsGe : (1 : ℝ) ≤ |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk
  rcases eq_or_ne x 0 with rfl | hx
  · calc c * |((0 : ℤ) : ℝ)| ^ ((1 : ℝ) / 2 - δ) ≤ 1 * 1 := by
          gcongr
          simpa using Real.zero_rpow_le_one ((1 : ℝ) / 2 - δ)
      _ ≤ _ := by simpa using hDiffAbsGe
  have hx1 : (1 : ℝ) ≤ |(x : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hx
  rcases eq_or_ne y 0 with rfl | hy
  · calc c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - δ) ≤ 1 * |(x : ℝ)| ^ (3 : ℝ) := by
          gcongr
          linarith
      _ = _ := by
          rw [one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          push_cast
          simp [abs_pow]
  have h := hK 1 1 x y 3 2 one_ne_zero one_ne_zero hx hy (by norm_num) (by norm_num)
    (by simpa using hk)
  have hRadOne : integerRadical 1 = 1 := by simp [integerRadical, abcRadical]
  simp only [Int.cast_one, one_mul, hRadOne, Nat.cast_one] at h
  set t : ℝ := |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|
  set a : ℝ := |(x : ℝ)|
  have ha0 : 0 ≤ a := abs_nonneg _
  set e : ℝ := 1 - (1 + ε) * ((1 : ℝ) / ((3 : ℕ) : ℝ) + 1 / ((2 : ℕ) : ℝ)) with heDef2
  have he : e = 1 / 6 - 5 / 6 * ε := by rw [heDef2]; push_cast; ring
  have he0 : 0 ≤ e := by rw [he]; linarith
  have hPowLe : a ^ (3 * e) ≤ K * t ^ (1 + ε) := by
    refine le_trans ?_ h
    rw [Real.rpow_mul ha0, show a ^ (3 : ℝ) = |(x : ℝ)| ^ 3 by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow (by positivity) (by rw [abs_pow]; exact le_max_left _ _) he0
  have hExpLe : ((1 : ℝ) / 2 - δ) * (1 + ε) ≤ 3 * e := by
    rw [he]; nlinarith [mul_pos hδ hε]
  have htNonneg : 0 ≤ t := abs_nonneg _
  rw [← Real.rpow_le_rpow_iff (by positivity) htNonneg (by linarith : (0 : ℝ) < 1 + ε),
    Real.mul_rpow hc0.le (by positivity), ← Real.rpow_mul ha0]
  calc c ^ (1 + ε) * a ^ (((1 : ℝ) / 2 - δ) * (1 + ε)) ≤ c * a ^ (3 * e) := by
        gcongr
        simpa using Real.rpow_le_rpow_of_exponent_ge hc0 hc1 (by linarith : (1 : ℝ) ≤ 1 + ε)
    _ ≤ c * (K * t ^ (1 + ε)) := by gcongr
    _ = c * K * t ^ (1 + ε) := by ring
    _ ≤ 1 * t ^ (1 + ε) := by
        gcongr
        calc c * K ≤ c * max K 1 := by gcongr; exact le_max_left _ _
          _ = 1 := inv_mul_cancel₀ hM.ne'
    _ = t ^ (1 + ε) := one_mul _

end ArithmeticResults
