/- Reading edition
Shows that admissible parameters within an environment satisfy a list of scale
inequalities relating T, the peak height, G, Λ and low digit sums.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ScaleParameterChecks

open ZeroEstimates AuxiliaryTheory MetricCone ZetaTheory.TransferCertificate ZetaTheory.SieveParams

theorem exists_scale_and_low_digit_sum_bounds : ∃ c : ℕ, ∀ {sc : InfiniteDepthScaling} {h η β Θ : ℝ} {r M : ℕ} {k₀ : ℤ}, ParameterSet h η β r k₀ →
    WeightedStepFiberCompatibility.ScaleBounds7 c Θ sc h η M → (segmentDegree β r : ℝ) ≤ Θ → 1 / β ≤ Θ →
    (3 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
    sc.T ≤ ((Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) : ℝ≥0) : ℝ) ∧
    ((Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) : ℝ≥0) : ℝ) ≤ sc.G ∧
    sc.G ^ 100 ≤ sc.ω.Λ ∧
    (((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (segmentDegree β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
    PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 5 ∧
    2 / ((Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) : ℝ≥0) : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 5 ∧
    0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  refine ⟨3000, ?_⟩
  intro sc h η β Θ r M k₀ hN hE hEta hβ
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hBetaPos : 0 < β := hN.betaPos
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hRhoLower : 1200 * (r : ℝ) ≤ (segmentDegree β r : ℝ) := by
    have h1 : 60 * (r : ℝ) / β ≤ (segmentDegree β r : ℝ) := Nat.le_ceil _
    have h2 : 1200 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hBetaPos]; nlinarith [hN.beta_le_one_twentieth]
    linarith
  have hΘ : (1200 : ℝ) ≤ Θ := by linarith
  have hThetaLower : 1200 * (r : ℝ) ≤ Θ := by linarith
  have hThetaPowLeT : Θ ^ 3000 ≤ sc.T := hE.powerBound2
  have hThetaCubeLe : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg (by linarith) _) hThetaPowLeT (by norm_num)
    have h2 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h2] at h1; exact h1
  have hThetaLeCube : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hsq : 1200 ≤ Θ ^ 2 := by nlinarith
  have hThetaCubeLower : 1200 * Θ ≤ Θ ^ 3 := by
    calc 1200 * Θ ≤ Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right hsq (by linarith)
      _ = Θ ^ 3 := by ring
  have hThetaLeT2 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hThetaPowLeT
  have hTLeH : sc.T ≤ h := le_trans (le_self_pow₀ hOneLeT (by norm_num)) hE.threshold_le_half
  have hρ : (shiftedLevelCount β r : ℝ) = (segmentDegree β r : ℝ) + 2 * r := by simp [shiftedLevelCount]
  have hRhoLower2 : (1200 : ℝ) ≤ (shiftedLevelCount β r : ℝ) := by rw [hρ]; nlinarith
  have hRhoUpper : (shiftedLevelCount β r : ℝ) ≤ 2 * Θ := by rw [hρ]; nlinarith
  have hNonneg : 0 ≤ scaledHeight2 h * shiftedLevelCount β r :=
    mul_nonneg (by unfold scaledHeight2; linarith [hN.h_pos]) (Nat.cast_nonneg _)
  have hA : ((Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) : ℝ≥0) : ℝ) = 7 / 5 * h * shiftedLevelCount β r := by
    rw [Real.coe_toNNReal _ hNonneg]; rfl
  have hHTLower : 100 ≤ h * sc.T := by nlinarith
  have hG : (h * sc.T) ^ 2 ≤ sc.G :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hE.scaleCondition
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hE.lambdaLower2
  · have hinv : (((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      exact inv_le_one_of_one_le₀ (by linarith)
    have hTwoRCast : ((2 * r : ℝ≥0) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [hTwoRCast]; nlinarith
  · unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  · rw [hA]; unfold PrimePowerApproximation.lowDigitSum
    have hinv : sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have hB : 2 * sc.T ≤ 7 / 5 * h * shiftedLevelCount β r := by nlinarith
    have hB0 : 0 < 7 / 5 * h * (shiftedLevelCount β r : ℝ) := by nlinarith
    rw [div_le_iff₀ hB0]
    calc (2 : ℝ) = sc.T⁻¹ * (2 * sc.T) := by field_simp
      _ ≤ sc.T⁻¹ * (7 / 5 * h * shiftedLevelCount β r) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) * (7 / 5 * h * shiftedLevelCount β r) := mul_le_mul_of_nonneg_right hinv hB0.le
  · unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_nonneg hTPos.le _

end ZetaTheory.SieveParams.ScaleParameterChecks
