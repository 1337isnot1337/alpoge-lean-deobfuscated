/- Reading edition
Records that the k-th error level equals T^(-(1/3)^k) and derives numeric comparisons for
huge T, including 200 ≤ T^(1/1100) and a chain of factor-200 gaps between consecutive
levels.
-/

module

public import P.Zeta.W.WeightedPushedFamilyValuation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.Approximation15

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag

variable {w : ZeroEstimates.Setup2}

theorem two_hundred_le_T_rpow {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) : (200 : ℝ) ≤ sc.T ^ (1 / 1100 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hScaled8.1
  have h1 : (200 : ℝ) ^ 1100 ≤ sc.T := by
    calc (200 : ℝ) ^ 1100 ≤ (10 ^ 3) ^ 1100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 1100
      _ = 10 ^ 3300 := by rw [← pow_mul]
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT
  have h2 : ((200 : ℝ) ^ 1100) ^ (1 / 1100 : ℝ) = 200 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (200 : ℝ) = ((200 : ℝ) ^ 1100) ^ (1 / 1100 : ℝ) := h2.symm
    _ ≤ sc.T ^ (1 / 1100 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

theorem mul_neg_rpow_le_of_exponent_gap {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) {a b : ℝ} (hab : 1 / 1100 ≤ b - a) :
    200 * sc.T ^ (-b) ≤ sc.T ^ (-a) := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hScaled8.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have h1 : (200 : ℝ) ≤ sc.T ^ (b - a) :=
    (two_hundred_le_T_rpow hScaled8).trans (Real.rpow_le_rpow_of_exponent_le hOneLeT5 hab)
  have h2 : sc.T ^ (-a) = sc.T ^ (b - a) * sc.T ^ (-b) := by
    rw [← Real.rpow_add hTPos4]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hTPos4.le _)

theorem error_level_eq_rpow {sc : InfiniteDepthScaling} (k : ℕ) : PrimePowerApproximation.lowDigitSum sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := rfl

theorem error_level_chain_bounds {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) :
    sc.T ^ (1 / 1000 : ℝ) * PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 6 / 200 ∧ 1 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 6 / 200 ∧
      PrimePowerApproximation.lowDigitSum sc 6 ≤ PrimePowerApproximation.lowDigitSum sc 7 / 200 ∧ PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 7 / 200 ∧
      1 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 7 / 200 ∧ PrimePowerApproximation.lowDigitSum sc 6 ≤ 1 / 8 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hScaled8.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hinv : 1 / sc.T = sc.T ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, one_div]
  have hPowMul : sc.T ^ (1 / 1000 : ℝ) * PrimePowerApproximation.lowDigitSum sc 5 = sc.T ^ (-(757 / 243000 : ℝ)) := by
    rw [error_level_eq_rpow, ← Real.rpow_add hTPos4]
    norm_num
  have hLowSixEq : PrimePowerApproximation.lowDigitSum sc 6 = sc.T ^ (-(1 / 729 : ℝ)) := by rw [error_level_eq_rpow]; norm_num
  have hLowSevenEq : PrimePowerApproximation.lowDigitSum sc 7 = sc.T ^ (-(1 / 2187 : ℝ)) := by rw [error_level_eq_rpow]; norm_num
  have e1 : PrimePowerApproximation.lowDigitSum sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [error_level_eq_rpow]; norm_num
  have g1 := mul_neg_rpow_le_of_exponent_gap hScaled8 (a := 1 / 729) (b := 757 / 243000) (by norm_num)
  have g2 := mul_neg_rpow_le_of_exponent_gap hScaled8 (a := 1 / 729) (b := 1) (by norm_num)
  have hThetaLe729 := mul_neg_rpow_le_of_exponent_gap hScaled8 (a := 1 / 2187) (b := 1 / 729) (by norm_num)
  have hThetaLeThird := mul_neg_rpow_le_of_exponent_gap hScaled8 (a := 1 / 2187) (b := 1 / 3) (by norm_num)
  have hThetaLeOne := mul_neg_rpow_le_of_exponent_gap hScaled8 (a := 1 / 2187) (b := 1) (by norm_num)
  have hThetaLeZero := mul_neg_rpow_le_of_exponent_gap hScaled8 (a := 0) (b := 1 / 729) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at hThetaLeZero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPowMul, hLowSixEq]; linarith
  · rw [hinv, hLowSixEq]; linarith
  · rw [hLowSixEq, hLowSevenEq]; linarith
  · rw [e1, hLowSevenEq]; linarith
  · rw [hinv, hLowSevenEq]; linarith
  · rw [hLowSixEq]; linarith

end ZetaTheory.GradedFlag.Approximation15
