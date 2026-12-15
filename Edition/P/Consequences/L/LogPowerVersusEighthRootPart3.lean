/- Reading edition
Bounds the m-th power of log x by (8m)^m times x^(1/8) for all x ≥ 1, splitting on whether
m is zero.
-/

module
public import P.Consequences.G.GaloisImageAndModularApproximationBounds

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

theorem log_pow_le_rpow_eighth {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    log x ^ m ≤ (8 * m) ^ m * x ^ (1 / 8 : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 8)
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hEightMul2 : (0 : ℝ) < 8 * m := by positivity
    set t := log x / (8 * m) with ht
    have hPos12 : 0 ≤ t := div_nonneg (Real.log_nonneg hx) hEightMul2.le
    have hte : t ≤ exp t := by linarith [Real.add_one_le_exp t]
    have hlog : log x = 8 * m * t := by rw [ht]; field_simp
    have hPowBound8 : t ^ m ≤ exp t ^ m := pow_le_pow_left₀ hPos12 hte m
    have hExp : exp t ^ m = x ^ (1 / 8 : ℝ) := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by linarith), hlog]
      congr 1
      ring
    rw [hlog, mul_pow, ← hExp]
    exact mul_le_mul_of_nonneg_left hPowBound8 (by positivity)

end ArithmeticResults
