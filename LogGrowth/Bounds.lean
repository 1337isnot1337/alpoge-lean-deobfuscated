import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Original mathematics by Alpöge, Anonymous and Claude.
The exponent gap q − p absorbs the logarithm and its constant coefficient.
-/

namespace LogGrowth

open Filter

-- project-zeros · P.M12326 · lines 12–32 · adapted
theorem absorbLogPower (C p q : ℝ) (k : ℕ) (hpq : p < q) :
    ∀ᶠ x : ℝ in atTop, C * (x ^ p * Real.log x ^ k) ≤ x ^ q := by
  have small := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.mpr hpq)).const_mul_left C
  filter_upwards [small.bound zero_lt_one, eventually_gt_atTop (0 : ℝ)] with x hx hxpos
  rw [one_mul, Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hx
  calc
    C * (x ^ p * Real.log x ^ k) = x ^ p * (C * Real.log x ^ k) := mul_left_comm _ _ _
    _ ≤ x ^ p * x ^ (q - p) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) (Real.rpow_nonneg hxpos.le _)
    _ = x ^ q := by rw [← Real.rpow_add hxpos, add_sub_cancel]

-- project-zeros · P.M12326 · lines 34–37 · adapted
theorem absorbLog (C q : ℝ) (hq : 0 < q) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ≤ x ^ q := by
  simpa using absorbLogPower C 0 q 1 hq

-- project-zeros and project-zilber-pink · P.M92776 · lines 8–26 · adapted
theorem scaledLogPower (D : ℝ) (c : ℕ) :
    ∀ᶠ m : ℕ in atTop, (D * Real.log m) ^ c ≤ m := by
  have bound := absorbLogPower (D ^ c) 0 1 c zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually bound] with m hm
  simpa [mul_pow] using hm

end LogGrowth
