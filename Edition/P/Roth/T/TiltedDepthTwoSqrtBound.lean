/- Reading edition
Proves that any depth-two simple admissible exponent satisfies the lower bound √(2d) ≤ κ
for every positive degree d.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

namespace ArithmeticCore.Roth2

theorem tilted_depth_two_sqrt_bound : tiltedDepthTwoSqrtBound := by
  intro d κ _hd hk
  obtain ⟨h2, hineq⟩ := hk
  have hκ : 0 < κ := by linarith
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hPowBound8 : κ ^ (2 * 2) = κ ^ 4 := by norm_num
  rw [hPowBound8] at hineq
  have h1 : 4 * κ ^ 2 ≤ (4 * (κ - 1)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℝ) ≤ 3 * κ - 2)]
  have hA : (d : ℝ) * (4 * κ ^ 2) ≤ κ ^ 4 :=
    le_trans (mul_le_mul_of_nonneg_left h1 hdNonneg) hineq
  have hB : κ ^ 2 * (4 * d) ≤ κ ^ 2 * κ ^ 2 := by linarith
  have hC : 4 * (d : ℝ) ≤ κ ^ 2 := le_of_mul_le_mul_left hB (by positivity)
  calc Real.sqrt (2 * d) ≤ Real.sqrt (κ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = κ := Real.sqrt_sq hκ.le

end ArithmeticCore.Roth2
