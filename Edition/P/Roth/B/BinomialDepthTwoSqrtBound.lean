/- Reading edition
Evaluates the depth-two binomial upper tail as 3s² − 2s³ and deduces the √(2d) lower bound
for depth-two admissible exponents.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

namespace ArithmeticCore.Roth2

theorem binomial_upper_tail_two (s : ℝ) : binomialUpperTail 2 s = 3 * s ^ 2 - 2 * s ^ 3 := by
  simp only [binomialUpperTail, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose] <;> ring

theorem binomial_depth_two_sqrt_bound : binomialDepthTwoSqrtBound := by
  intro d κ _ hadm
  obtain ⟨hκ, hd⟩ := hadm
  have hKappaPos : 0 < κ := by linarith
  have hs0 : 0 < 1 / κ := by positivity
  have hSqrtLe4 : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have hsk : 1 / κ * κ = 1 := one_div_mul_cancel hKappaPos.ne'
  have h2 : 2 * (1 / κ) ^ 2 ≤ binomialUpperTail 2 (1 / κ) := by
    rw [binomial_upper_tail_two]
    nlinarith [mul_nonneg (sq_nonneg (1 / κ)) (by linarith : (0 : ℝ) ≤ 1 - 2 * (1 / κ))]
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h3 : (d : ℝ) * (2 * (1 / κ) ^ 2) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h2 hdNonneg) hd
  have h4 : 2 * (d : ℝ) ≤ κ ^ 2 := by
    have e1 : (1 / κ * κ) ^ 2 = 1 := by rw [hsk]; norm_num
    have e2 : (d : ℝ) * (2 * (1 / κ) ^ 2) * κ ^ 2 = 2 * d := by linear_combination (2 * (d : ℝ)) * e1
    calc 2 * (d : ℝ) = (d : ℝ) * (2 * (1 / κ) ^ 2) * κ ^ 2 := e2.symm
      _ ≤ 1 * κ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg κ)
      _ = κ ^ 2 := one_mul _
  calc Real.sqrt (2 * d) ≤ Real.sqrt (κ ^ 2) := Real.sqrt_le_sqrt h4
    _ = κ := Real.sqrt_sq hKappaPos.le

end ArithmeticCore.Roth2
