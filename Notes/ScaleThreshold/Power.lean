import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # An explicit threshold for exponential domination -/

namespace ScaleThreshold

/-- Apply 1 + u ≤ exp u at u = x / 2 − 1 and use 2 ≤ exp 1. -/
theorem half_exp (x : ℝ) : x ≤ Real.exp (x / 2) := by
  have tangent : x / 2 ≤ Real.exp (x / 2 - 1) := by
    simpa using Real.add_one_le_exp (x / 2 - 1)
  have two : 2 ≤ Real.exp 1 := by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1
  calc
    x = 2 * (x / 2) := by ring
    _ ≤ 2 * Real.exp (x / 2 - 1) := by gcongr
    _ ≤ Real.exp 1 * Real.exp (x / 2 - 1) := by gcongr
    _ = Real.exp (x / 2) := by rw [← Real.exp_add, add_sub_cancel]

/-- Split t as K times t/K. Each factor fits below exp ((t/K)/2). -/
theorem power (t : ℝ) (K : ℕ) (h : 2 * (K : ℝ) * Real.log K ≤ t) :
    t ^ K ≤ Real.exp t := by
  by_cases zero : K = 0
  · subst K
    simpa using h
  have pos : 0 < (K : ℝ) := by positivity
  have ht : 0 ≤ t := (mul_nonneg (by positivity) (Real.log_natCast_nonneg K)).trans h
  let s := t / K
  have split : (K : ℝ) * s = t := mul_div_cancel₀ _ pos.ne'
  have left : (K : ℝ) ≤ Real.exp (s / 2) := by
    apply (Real.log_le_iff_le_exp pos).mp
    rw [le_div_iff₀ (by norm_num), mul_comm]
    apply le_of_mul_le_mul_left _ pos
    rw [split, ← mul_assoc, mul_comm (K : ℝ)]
    exact h
  have step : t ≤ Real.exp s := calc
    t = (K : ℝ) * s := split.symm
    _ ≤ Real.exp (s / 2) * Real.exp (s / 2) :=
      mul_le_mul left (half_exp s) (div_nonneg ht pos.le) (Real.exp_pos _).le
    _ = Real.exp s := by rw [← Real.exp_add, add_halves]
  calc
    t ^ K ≤ Real.exp s ^ K := pow_le_pow_left₀ ht step K
    _ = Real.exp t := by rw [← Real.exp_nat_mul, split]

/-- The logarithmic threshold never exceeds the simpler square threshold. -/
theorem exponent_le_square (K : ℕ) : 2 * (K : ℝ) * Real.log K ≤ (K : ℝ) ^ 2 := by
  by_cases zero : K = 0
  · simp [zero]
  have pos : 0 < (K : ℝ) := by positivity
  have bound := (Real.log_le_iff_le_exp pos).mpr (half_exp K)
  calc
    _ ≤ 2 * (K : ℝ) * (K / 2 : ℝ) := by gcongr
    _ = _ := by ring

end ScaleThreshold
