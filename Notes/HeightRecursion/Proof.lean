import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A factorial bound for the logarithmic term in height recursion -/

namespace HeightRecursion

/-- Apply the exponential tangent inequality to x / B, raised to the B-th power. -/
theorem power_tangent (B : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ B ≤ (B : ℝ) ^ B * Real.exp (x - B) := by
  by_cases hB : B = 0
  · simpa [hB] using Real.one_le_exp_iff.mpr hx
  have nz : (B : ℝ) ≠ 0 := by exact_mod_cast hB
  have h := Real.one_sub_div_pow_le_exp_neg (n := B) (t := B - x) (sub_le_self _ hx)
  rw [neg_sub] at h
  calc
    x ^ B = ((B : ℝ) * (1 - (B - x) / B)) ^ B := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ nz, sub_sub_cancel]
    _ ≤ (B : ℝ) ^ B * Real.exp (x - B) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Moving from B to B+1 costs a factor of at most exp 1 after dividing by B!. -/
theorem peak_bound (B : ℕ) (hB : 1 ≤ B) :
    (B : ℝ) ^ B ≤ B.factorial * Real.exp (B - 1 : ℝ) := by
  induction B, hB using Nat.le_induction with
  | base => simp
  | succ B _ ih =>
    have step := power_tangent B (x := B + 1) (by positivity)
    rw [add_sub_cancel_left] at step
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ']
    calc
      _ ≤ ((B : ℝ) + 1) * ((B : ℝ) ^ B * Real.exp 1) := by gcongr
      _ ≤ ((B : ℝ) + 1) * (B.factorial * Real.exp (B - 1 : ℝ) * Real.exp 1) := by gcongr
      _ = _ := by rw [mul_assoc (B.factorial : ℝ), ← Real.exp_add, sub_add_cancel,
        add_sub_cancel_right, mul_assoc]

-- Project 06 · P.M52806 · w439130.w906888.w992759 · lines 6–11 · adapted
/-- The exponent shift cancels precisely when x = 1 + log d. -/
theorem log_power (B : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    (1 + Real.log d) ^ B ≤ (B.factorial : ℝ) * d := by
  by_cases hB : B = 0
  · simpa [hB] using hd
  have hd' : 0 < d := zero_lt_one.trans_le hd
  calc
    _ ≤ (B : ℝ) ^ B * Real.exp (1 + Real.log d - B) :=
      power_tangent B (add_nonneg zero_le_one (Real.log_nonneg hd))
    _ ≤ B.factorial * Real.exp (B - 1 : ℝ) * Real.exp (1 + Real.log d - B) :=
      mul_le_mul_of_nonneg_right (peak_bound B (Nat.one_le_iff_ne_zero.mpr hB)) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, show (B : ℝ) - 1 + (1 + Real.log d - B) = Real.log d by ring,
        Real.exp_log hd']

-- Project 06 · P.M52806 · w439130.w906888.w460597 · lines 25–47 · adapted
/-- Keep the discriminant term additive, using only that B! is at least one. -/
theorem height_bound (B : ℕ) {d L : ℝ} (hd : 1 ≤ d) (hL : 0 ≤ L)
    (hdeg : d + L / d ≤ 1 + 2 * L) :
    (B : ℝ) * ((1 + Real.log d) ^ B + L / d) ≤ (B : ℝ) * B.factorial * (1 + 2 * L) := by
  have fact : 1 ≤ (B.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos B
  have second : L / d ≤ B.factorial * (L / d) := le_mul_of_one_le_left (by positivity) fact
  calc
    _ ≤ (B : ℝ) * (B.factorial * d + B.factorial * (L / d)) :=
      mul_le_mul_of_nonneg_left (add_le_add (log_power B hd) second) (Nat.cast_nonneg _)
    _ = (B : ℝ) * B.factorial * (d + L / d) := by rw [← mul_add, ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hdeg (by positivity)

end HeightRecursion
