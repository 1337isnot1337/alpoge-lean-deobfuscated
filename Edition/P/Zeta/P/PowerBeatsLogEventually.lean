/- Reading edition
Proves eventually_mul_rpow_log_pow_le: for p < q, eventually in x a constant times
x^p * (log x)^k is at most x^q. It also proves eventually_mul_log_le_rpow: for q > 0,
eventually a constant times log x is at most x^q.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace ZetaTheory.ParameterEstimates

open Real Filter

theorem eventually_mul_rpow_log_pow_le (C p q : ℝ) (k : ℕ) (hpq : p < q) :
    ∀ᶠ x : ℝ in atTop, C * (x ^ p * Real.log x ^ k) ≤ x ^ q := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.2 hpq)).bound
    (c := 1 / (|C| + 1)) (by positivity)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx h1
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg h1.le
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl k),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  have hsplit : x ^ q = x ^ p * x ^ (q - p) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
  have hq : 0 < x ^ (q - p) := Real.rpow_pos_of_pos hx0 _
  have hc : |C| * (1 / (|C| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  calc C * (x ^ p * Real.log x ^ k) ≤ |C| * (x ^ p * Real.log x ^ k) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (x ^ p * (1 / (|C| + 1) * x ^ (q - p))) := by gcongr
    _ = (|C| * (1 / (|C| + 1))) * (x ^ p * x ^ (q - p)) := by ring
    _ ≤ 1 * (x ^ p * x ^ (q - p)) := by gcongr
    _ = x ^ q := by rw [hsplit, one_mul]

theorem eventually_mul_log_le_rpow (C q : ℝ) (hq : 0 < q) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ≤ x ^ q := by
  filter_upwards [eventually_mul_rpow_log_pow_le C 0 q 1 hq] with x hx
  simpa [Real.rpow_zero, pow_one] using hx

end ZetaTheory.ParameterEstimates
