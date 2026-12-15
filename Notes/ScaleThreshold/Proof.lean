import Notes.ScaleThreshold.Power
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A common cutoff for lower bounds on log J and upper bounds on its powers -/

namespace ScaleThreshold

/-- R controls the size of log J. K controls which powers of log J must fit below J. -/
def cutoff (K R : ℕ) : ℕ := max (3 ^ R) (K ^ (2 * K))

private theorem log_three : 1 ≤ Real.log 3 :=
  (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le

private theorem power_pos (K : ℕ) : 0 < (K : ℝ) ^ (2 * K) := by
  rcases Nat.eq_zero_or_pos K with rfl | h
  · simp
  · positivity

/-- The two requirements can be imposed separately. -/
theorem above (K R : ℕ) (J : ℝ) (hR : 1 ≤ R) (hJ : (cutoff K R : ℝ) ≤ J) :
    (R : ℝ) ≤ Real.log J ∧ ∀ a : ℕ, a ≤ K → Real.log J ^ a ≤ J := by
  unfold cutoff at hJ
  push_cast at hJ
  obtain ⟨hThree, hPower⟩ := max_le_iff.mp hJ
  have lower : (R : ℝ) ≤ Real.log J := by
    have h := Real.log_le_log (by positivity) hThree
    rw [Real.log_pow] at h
    exact (le_mul_of_one_le_right (by positivity) log_three).trans h
  have hK := Real.log_le_log (power_pos K) hPower
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hK
  have one : 1 ≤ Real.log J := (Nat.one_le_cast.mpr hR).trans lower
  refine ⟨lower, fun a ha => (pow_le_pow_right₀ one ha).trans ?_⟩
  exact (power _ K hK).trans_eq (Real.exp_log ((power_pos K).trans_le hPower))

/-- Both terms of the maximum are strictly below the old product for positive K and R. -/
theorem cutoff_lt {K R : ℕ} (hK : 0 < K) (hR : 0 < R) :
    cutoff K R < 3 ^ (K ^ 2 + R) := by
  have bound : K ^ (2 * K) ≤ 3 ^ (K ^ 2) := by
    suffices (K : ℝ) ^ (2 * K) ≤ 3 ^ (K ^ 2) by exact_mod_cast this
    rw [← Real.log_le_log_iff (power_pos K) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    exact (exponent_le_square K).trans (le_mul_of_one_le_right (sq_nonneg _) log_three)
  refine max_lt (Nat.pow_lt_pow_right (by decide) ?_) (bound.trans_lt ?_)
  · exact Nat.lt_add_of_pos_left (by positivity)
  · exact Nat.pow_lt_pow_right (by decide) (Nat.lt_add_of_pos_right hR)

end ScaleThreshold
