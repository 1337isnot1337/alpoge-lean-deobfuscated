/- Reading edition
Shows that for large enough exponent c the sixth low-digit sum dominates four times the
fifth plus a power-saving term, uniformly for multiples up to 2Θ².
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.DigitAbsorption

open ZeroEstimates

theorem lowDigitSum_six_absorbs (C : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : InfiniteDepthScaling) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    4 * (20 * PrimePowerApproximation.lowDigitSum sc 5 + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ))) ≤ PrimePowerApproximation.lowDigitSum sc 6 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 2 * Θ ^ 2 →
        PrimePowerApproximation.lowDigitSum sc 5 + x * (4 * (20 * PrimePowerApproximation.lowDigitSum sc 5 + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ)))) ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
  refine ⟨729 * (C + 4), fun c hc sc Θ hΘ hThetaPowLe => ?_⟩
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hThetaPowLe
  set y : ℝ := sc.T ^ ((1 : ℝ) / 729) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hTPos _
  have hRpowEq : ∀ k : ℕ, sc.T ^ (-((1 : ℝ) / 729 * k)) = (y ^ k)⁻¹ := by
    intro k
    rw [Real.rpow_neg hTPos.le, hy, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
  have hRpowEighty : sc.T ^ (-(1 / 81 : ℝ)) = (y ^ 9)⁻¹ := by
    rw [← hRpowEq]; norm_num
  have hDigitFive : PrimePowerApproximation.lowDigitSum sc 5 = (y ^ 3)⁻¹ := by
    rw [← hRpowEq]; unfold PrimePowerApproximation.lowDigitSum; norm_num
  have hDigitSix : PrimePowerApproximation.lowDigitSum sc 6 = (y ^ 1)⁻¹ := by
    rw [← hRpowEq]; unfold PrimePowerApproximation.lowDigitSum; norm_num
  have hThetaPowLeY : Θ ^ (C + 4) ≤ y := by
    have h1 : (Θ ^ c) ^ ((1 : ℝ) / 729) ≤ y := Real.rpow_le_rpow (by positivity) hThetaPowLe (by norm_num)
    have h2 : (Θ ^ c) ^ ((1 : ℝ) / 729) = Θ ^ ((c : ℝ) / 729) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      ring
    have h3 : Θ ^ (((C + 4 : ℕ) : ℝ)) ≤ Θ ^ ((c : ℝ) / 729) := by
      apply Real.rpow_le_rpow_of_exponent_le hOneLeTheta
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : (C + 4) * 729 ≤ c)
    rw [Real.rpow_natCast] at h3
    rw [h2] at h1
    linarith
  have hPc : 1 ≤ Θ ^ C := one_le_pow₀ hOneLeTheta
  have hHundredFour : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
  have hHundredTwo : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hΘ 2
  have hy1 : Θ ^ C * Θ ^ 4 ≤ y := by rw [← pow_add]; exact hThetaPowLeY
  have hThetaFourLe : Θ ^ 4 ≤ Θ ^ C * Θ ^ 4 := le_mul_of_one_le_left (by positivity) hPc
  have hThetaCLeY : Θ ^ C ≤ y := by nlinarith
  have hTwoThetaSq : 2 * Θ ^ 2 ≤ Θ ^ 4 := by nlinarith [show Θ ^ 4 = Θ ^ 2 * Θ ^ 2 by ring]
  have hxy : 2 * Θ ^ 2 ≤ y := by linarith
  have hHundredLeY : 100 ≤ y := by nlinarith
  have hyLeYSix : y ≤ y ^ 6 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hySixNonneg : 0 ≤ y ^ 6 := by positivity
  have hz : 0 ≤ (y ^ 9)⁻¹ := by positivity
  have a3 : (y ^ 3)⁻¹ = y ^ 6 * (y ^ 9)⁻¹ := by field_simp <;> ring
  have a1 : (y ^ 1)⁻¹ = y ^ 8 * (y ^ 9)⁻¹ := by field_simp <;> ring
  have hSumLeYSix : 80 * y ^ 6 + 4 * Θ ^ C ≤ 84 * y ^ 6 := by linarith
  have hYSevenLeYEight : 85 * y ^ 7 ≤ y ^ 8 := by
    have e : y ^ 8 = y ^ 7 * y := by ring
    rw [e]
    nlinarith [pow_nonneg hy0.le 7]
  have hYSixLeYSeven : y ^ 6 ≤ y ^ 7 := by
    have e : y ^ 7 = y ^ 6 * y := by ring
    rw [e]
    nlinarith
  constructor
  · rw [hDigitFive, hDigitSix, hRpowEighty, a3, a1]
    have hySevenNonneg : 0 ≤ y ^ 7 := by positivity
    have hSumLeYEight : 80 * y ^ 6 + 4 * Θ ^ C ≤ y ^ 8 := by linarith
    calc 4 * (20 * (y ^ 6 * (y ^ 9)⁻¹) + Θ ^ C * (y ^ 9)⁻¹) = (80 * y ^ 6 + 4 * Θ ^ C) * (y ^ 9)⁻¹ := by ring
      _ ≤ y ^ 8 * (y ^ 9)⁻¹ := mul_le_mul_of_nonneg_right hSumLeYEight hz
  · intro x hx0 hx
    rw [hDigitFive, hDigitSix, hRpowEighty, a3, a1]
    have s1 : x * (80 * y ^ 6 + 4 * Θ ^ C) ≤ y * (84 * y ^ 6) :=
      mul_le_mul (by linarith) hSumLeYSix (by positivity) (by linarith)
    have key : y ^ 6 + x * (80 * y ^ 6 + 4 * Θ ^ C) ≤ y ^ 8 := by
      have e : y * (84 * y ^ 6) = 84 * y ^ 7 := by ring
      linarith
    calc y ^ 6 * (y ^ 9)⁻¹ + x * (4 * (20 * (y ^ 6 * (y ^ 9)⁻¹) + Θ ^ C * (y ^ 9)⁻¹))
        = (y ^ 6 + x * (80 * y ^ 6 + 4 * Θ ^ C)) * (y ^ 9)⁻¹ := by ring
      _ ≤ y ^ 8 * (y ^ 9)⁻¹ := mul_le_mul_of_nonneg_right key hz

end ZetaTheory.Filter.DigitAbsorption
