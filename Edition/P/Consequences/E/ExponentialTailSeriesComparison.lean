/- Reading edition
Shows that a weighted series with exponential factors at height 2M is bounded by e^(−4π)
times the same series at height one, by termwise comparison of exponentials.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem tsum_exp_tail_le_exp_mul_tsum (M : ℕ) (hM : 1 ≤ M) (b : ℕ → ℂ) :
    ∑' n : ℕ, ENNReal.ofReal ((M : ℝ) ^ 2 * ‖b n‖ ^ 2 * exp (-4 * π * n * (2 * (M : ℝ)) / M) /
        (4 * π * n)) ≤
      ENNReal.ofReal (exp (-4 * π)) * ∑' n : ℕ,
        ENNReal.ofReal ((M : ℝ) ^ 2 * ‖b n‖ ^ 2 * exp (-4 * π * n * 1 / M) / (4 * π * n)) := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n ↦ ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hExpBound : exp (-4 * π * n * (2 * (M : ℝ)) / M) ≤ exp (-4 * π) * exp (-4 * π * n * 1 / M) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : -4 * π * n * (2 * (M : ℝ)) / M = -8 * π * n := by
      field_simp
      ring
    have h2 : -4 * π * n * 1 / M = -4 * π * (n / M) := by ring
    have h3 : (n : ℝ) / M ≤ n := div_le_self (by positivity) hMr
    rw [h1, h2]
    nlinarith [Real.pi_pos]
  calc (M : ℝ) ^ 2 * ‖b n‖ ^ 2 * exp (-4 * π * n * (2 * (M : ℝ)) / M) / (4 * π * n)
      ≤ (M : ℝ) ^ 2 * ‖b n‖ ^ 2 * (exp (-4 * π) * exp (-4 * π * n * 1 / M)) / (4 * π * n) := by
        gcongr
    _ = _ := by ring

end ArithmeticResults
