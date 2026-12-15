/- Reading edition
Bounds exp((d−1−1/(n+1))A(1+log H)) by 3 raised to dA(1+H) for natural parameters using
elementary logarithmic estimates.
-/

module
public import P.Arithmetic.R.RadicalBoundReductionStatements

public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2

theorem exp_height_factor_le_three_pow : ExponentialHeightThreePowerBound := by
  intro d H A n
  have hH : Real.log (H : ℝ) ≤ (H : ℝ) := Real.log_le_self (Nat.cast_nonneg H)
  have hLogNonneg : 0 ≤ Real.log (H : ℝ) := Real.log_natCast_nonneg H
  have hA : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hn : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hLogBound : ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H) ≤ ((d * A * (1 + H) : ℕ) : ℝ) := by
    push_cast
    have hy : 0 ≤ (A : ℝ) * (1 + Real.log H) := by positivity
    calc ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H)
        = ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * ((A : ℝ) * (1 + Real.log H)) := by ring
      _ ≤ (d : ℝ) * ((A : ℝ) * (1 + Real.log H)) := mul_le_mul_of_nonneg_right (by linarith) hy
      _ ≤ (d : ℝ) * ((A : ℝ) * (1 + (H : ℝ))) := by gcongr
      _ = (d : ℝ) * A * (1 + H) := by ring
  calc Real.exp (((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H))
      ≤ Real.exp ((d * A * (1 + H) : ℕ) : ℝ) := Real.exp_le_exp.mpr hLogBound
    _ = Real.exp 1 ^ (d * A * (1 + H)) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (3 : ℝ) ^ (d * A * (1 + H)) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
    _ = ((3 ^ (d * A * (1 + H)) : ℕ) : ℝ) := by push_cast; rfl

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
