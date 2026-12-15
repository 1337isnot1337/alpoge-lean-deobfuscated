import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Original mathematics by Alpöge, Anonymous and Claude.
Project-zeros · P.M70553 · lines 11–74 · adapted.
-/

namespace Doubling

open Real

/-- Bound the number of steps and the cost per step by the same logarithm. -/
theorem steps {X Y : ℝ} (hx : 2 ≤ X) (hy : 1 ≤ Y) (hxy : Y ≤ 2 * X) :
    ∃ n : ℕ, Y ^ 2 ≤ 2 ^ n ∧ (n : ℝ) ≤ 15 / 2 * log X ∧
      log (2 ^ (n + 1) * Y) ≤ 8 * log X := by
  obtain ⟨k, below, above⟩ := exists_nat_pow_near (one_le_pow₀ hy (n := 2)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k + 1, above.le, ?_⟩
  have xp : 0 < X := by linarith
  have yp : 0 < Y := by linarith
  have two : 2 / 3 ≤ log 2 := by linarith [log_two_gt_d9]
  have lower := log_le_log (by norm_num : (0 : ℝ) < 2) hx
  have size := log_le_log yp hxy
  rw [log_mul (by norm_num) xp.ne'] at size
  have count := log_le_log (by positivity) below
  rw [log_pow, log_pow] at count
  push_cast at count
  constructor
  · push_cast
    linarith [mul_le_mul_of_nonneg_left two (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · rw [log_mul (by positivity) yp.ne', log_pow]
    push_cast
    linarith

/-- The two logarithmic factors cost 180, leaving one unit for the fixed cost. -/
theorem budget (R Θ A : ℝ) (hr : 1 ≤ R) (ht : 0 ≤ Θ) (ha : 100 ≤ A) :
    ∃ n : ℕ, (3 * R * (1 + Θ)) ^ 2 ≤ 2 ^ n ∧
      8 + n * A * (3 * R) * log (2 ^ (n + 1) * (3 * R) * (1 + Θ)) ≤
        181 * A * R * log (2 * R * (1 + Θ)) ^ 2 := by
  have rt := mul_nonneg (show 0 ≤ R by linarith) ht
  set X := 2 * R * (1 + Θ) with xdef
  have hx : 2 ≤ X := by rw [xdef]; nlinarith
  obtain ⟨n, cover, count, cost⟩ := steps (Y := 3 * R * (1 + Θ)) hx
    (by nlinarith) (by rw [xdef]; nlinarith)
  refine ⟨n, cover, ?_⟩
  have hl : 1 / 2 ≤ log X := by
    linarith [log_le_log (by norm_num : (0 : ℝ) < 2) hx, log_two_gt_d9]
  have fixed : 8 ≤ A * R * log X ^ 2 := by
    have ar : 100 ≤ A * R := by nlinarith
    nlinarith [mul_le_mul ar (show 1 / 4 ≤ log X ^ 2 by nlinarith) (by norm_num) (by linarith)]
  rw [mul_assoc ((2 : ℝ) ^ (n + 1)) (3 * R)]
  have variableCost := mul_le_mul_of_nonneg_left cost
    (show 0 ≤ (n : ℝ) * A * (3 * R) by positivity)
  have logNonneg : 0 ≤ log X := by linarith
  have stepCount := mul_le_mul_of_nonneg_right count
    (show 0 ≤ A * (3 * R) * (8 * log X) by positivity)
  linarith only [variableCost, stepCount, fixed]

theorem existsBudget : ∃ C : ℝ, 0 < C ∧ ∀ R Θ A : ℝ, 1 ≤ R → 0 ≤ Θ → 100 ≤ A →
    ∃ n : ℕ, (3 * R * (1 + Θ)) ^ 2 ≤ 2 ^ n ∧
      8 + n * A * (3 * R) * log (2 ^ (n + 1) * (3 * R) * (1 + Θ)) ≤
        C * A * R * log (2 * R * (1 + Θ)) ^ 2 :=
  ⟨181, by norm_num, budget⟩

end Doubling
