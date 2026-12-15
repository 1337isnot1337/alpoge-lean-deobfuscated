/- Reading edition
Uses 1 + log H ≤ 3 log H for H ≥ 2 to bound the exponential height factor by H raised to
3qA.
-/

module
public import P.Arithmetic.R.RadicalBoundReductionStatements

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2

open Real

namespace ExponentialHeightPowerBound

theorem one_add_log_le_three_mul_log {H : ℝ} (hH : 2 ≤ H) : 1 + log H ≤ 3 * log H := by
  have h2 : log 2 ≤ log H := Real.log_le_log (by norm_num) hH
  have h2' := Real.log_two_gt_d9
  linarith

theorem mul_one_add_log_le_mul_log {q A n : ℕ} {H : ℝ} (hH : 2 ≤ H) :
    ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + log H) ≤ ((3 * q * A : ℕ) : ℝ) * log H := by
  have hL := one_add_log_le_three_mul_log hH
  have hlog : 0 ≤ log H := Real.log_nonneg (by linarith)
  have hpos : 0 ≤ 1 + log H := by linarith
  have hinv : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + log H) ≤ q * A * (1 + log H) := by
        gcongr
        linarith
    _ ≤ q * A * (3 * log H) := by gcongr
    _ = ((3 * q * A : ℕ) : ℝ) * log H := by push_cast; ring

end ExponentialHeightPowerBound

open ExponentialHeightPowerBound in
theorem exp_height_le_height_pow : ExponentialHeightPowerBound := by
  intro q H A n hH
  have hHReal : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hPositive : (0 : ℝ) < H := by linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hPositive, mul_comm (log (H : ℝ))]
  exact Real.exp_le_exp.mpr (mul_one_add_log_le_mul_log hHReal)

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
