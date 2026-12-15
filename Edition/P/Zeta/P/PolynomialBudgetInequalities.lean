/- Reading edition
Proves polynomial inequalities in Θ, T and h used to absorb entropy, radius and error
budgets, such as entropy terms below (Θ³)² and weighted sums below 10 h T^16.
-/

module

public import P.Zeta.P.PathApproximationStability

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.BudgetInequalities

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem count_log_le_theta_cube_sq {Θ cSize2 m κ offset11 mPrime : ℝ} (hΘ : 100 ≤ Θ) (hCs : 0 ≤ cSize2) (hCsAddTwoLeTheta : cSize2 + 2 ≤ Θ) (hm1 : 1 ≤ m)
    (hmLeTheta : m ≤ Θ) (hOneLeKappa4 : 1 ≤ κ) (hKappaLeTheta2 : κ ≤ Θ) (hOffsetNonneg2 : 0 ≤ offset11) (hOffsetLeTheta : offset11 ≤ Θ) (hMPrimeNonneg : 0 ≤ mPrime)
    (hl : mPrime ≤ Θ ^ 2) : κ * (m + 1) * (offset11 + (cSize2 + 2) * m + (cSize2 + 2) * mPrime) + 1 ≤ (Θ ^ 3) ^ 2 := by
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hLambdaSumNonneg : 0 ≤ offset11 + (cSize2 + 2) * m + (cSize2 + 2) * mPrime := by positivity
  have h1 : (cSize2 + 2) * m ≤ Θ * Θ := mul_le_mul hCsAddTwoLeTheta hmLeTheta (by linarith) (by linarith)
  have h2 : (cSize2 + 2) * mPrime ≤ Θ * Θ ^ 2 := mul_le_mul hCsAddTwoLeTheta hl hMPrimeNonneg (by linarith)
  have h3 : Θ ≤ Θ ^ 3 := le_self_pow₀ hOneLeTheta (by norm_num)
  have e1 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  have h4 : Θ * Θ ≤ Θ ^ 3 := by nlinarith
  have hBounds2 : offset11 + (cSize2 + 2) * m + (cSize2 + 2) * mPrime ≤ 3 * Θ ^ 3 := by linarith
  have h5 : κ * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hKappaLeTheta2 (by linarith) (by linarith) (by linarith)
  have hKappaProductLe : κ * (m + 1) * (offset11 + (cSize2 + 2) * m + (cSize2 + 2) * mPrime) ≤ Θ * (2 * Θ) * (3 * Θ ^ 3) :=
    mul_le_mul h5 hBounds2 hLambdaSumNonneg (by positivity)
  have h7 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ hOneLeTheta
  have hPowerLe3 : 100 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e2 : Θ * (2 * Θ) * (3 * Θ ^ 3) = 6 * Θ ^ 5 := by ring
  have hPowerEq2 : (Θ ^ 3) ^ 2 = Θ * Θ ^ 5 := by ring
  linarith

theorem width_params_exist {T h : ℝ} (hT : 10 ^ 10 ≤ T) (hTLeH : T ≤ h) (hw : ∃ ω : PrimeWeights2, (h * T) ^ 1260 ≤ ω.Λ) :
    ApproxRegime ((h * T) ^ 9) (T ^ 2) T⁻¹ := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hOneLeH : (1 : ℝ) ≤ h := by linarith
  have hTSqLeHT : T * T ≤ h * T := mul_le_mul_of_nonneg_right hTLeH hTPos4.le
  have hTLeMulSelf : T ≤ T * T := le_mul_of_one_le_left hTPos4.le hOneLeT5
  have hOneLeHT : (1 : ℝ) ≤ h * T := by linarith
  have hTenPowTenLeTSq : (10 : ℝ) ^ 10 ≤ T ^ 2 := by rw [sq]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : h * T ≤ (h * T) ^ 9 := le_self_pow₀ hOneLeHT (by norm_num)
    linarith
  · linarith
  · have h1 : T ^ 2 ≤ (h * T) ^ 2 := pow_le_pow_left₀ (by positivity) (le_trans hTLeMulSelf hTSqLeHT) 2
    have h2 : (h * T) ^ 2 ≤ (h * T) ^ 9 := pow_le_pow_right₀ hOneLeHT (by norm_num)
    linarith
  · have h1 : (T ^ 2) ^ 8 ≤ (T * T) ^ 9 := by
      have e1 : (T ^ 2) ^ 8 = T ^ 16 := by ring
      have e2 : (T * T) ^ 9 = T ^ 18 := by ring
      rw [e1, e2]; exact pow_le_pow_right₀ hOneLeT5 (by norm_num)
    have h2 : (T * T) ^ 9 ≤ (h * T) ^ 9 := pow_le_pow_left₀ (by positivity) hTSqLeHT 9
    linarith
  · rw [one_div]; exact inv_anti₀ hTPos4 (by rw [sq]; exact hTLeMulSelf)
  · exact inv_le_one_of_one_le₀ hOneLeT5
  · obtain ⟨ω, hω⟩ := hw
    exact ⟨ω, by rw [← pow_mul]; exact hω⟩

theorem ten_h_T16_le {T h : ℝ} (hT : 10 ^ 10 ≤ T) (hTLeH : T ≤ h) : 10 * (h * T ^ 16) ≤ (h * T) ^ 9 / 10 ^ 9 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hPowerLe3 : T ^ 8 ≤ h ^ 8 := pow_le_pow_left₀ (by linarith) hTLeH 8
  have h0 : 0 ≤ h * T ^ 16 := mul_nonneg (by linarith) (by positivity)
  have hA : h * T ^ 17 ≤ (h * T) ^ 9 := by
    have e1 : (h * T) ^ 9 = h * h ^ 8 * T ^ 9 := by ring
    have e2 : h * T ^ 17 = h * T ^ 8 * T ^ 9 := by ring
    rw [e1, e2]
    have hHNonneg : 0 ≤ h := by linarith
    have := mul_le_mul_of_nonneg_left hPowerLe3 hHNonneg
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have e : h * T ^ 17 = (h * T ^ 16) * T := by ring
  have hB : (h * T ^ 16) * 10 ^ 10 ≤ (h * T ^ 16) * T := mul_le_mul_of_nonneg_left hT h0
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem product_le_theta_seven {a σ L Θ : ℝ} (hΘ : 100 ≤ Θ) (ha0 : 0 ≤ a) (ha : a ≤ 2 * Θ ^ 2) (hSigmaNonneg6 : 0 ≤ σ)
    (hσ : σ ≤ Θ ^ 3) (hLNonneg5 : 0 ≤ L) (hL : L ≤ 2 * Θ) : a * σ * (1 + L) ≤ Θ ^ 7 := by
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have h1 : a * σ ≤ 2 * Θ ^ 2 * Θ ^ 3 := mul_le_mul ha hσ hSigmaNonneg6 (by positivity)
  have h2 : a * σ * (1 + L) ≤ 2 * Θ ^ 2 * Θ ^ 3 * (3 * Θ) := mul_le_mul h1 (by linarith) (by linarith) (by positivity)
  have h3 : 100 * Θ ^ 6 ≤ Θ * Θ ^ 6 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e1 : 2 * Θ ^ 2 * Θ ^ 3 * (3 * Θ) = 6 * Θ ^ 6 := by ring
  have e2 : Θ ^ 7 = Θ * Θ ^ 6 := by ring
  have h4 : (0 : ℝ) ≤ Θ ^ 6 := by positivity
  linarith

theorem sq_add_le_nine_sq {a o : ℝ} (ha : 1 ≤ a) (h0 : 0 ≤ o) (h1 : o ≤ 1) : (a + o + 1) ^ 2 ≤ 9 * a ^ 2 := by
  have : a + o + 1 ≤ 3 * a := by linarith
  have h2 : (a + o + 1) ^ 2 ≤ (3 * a) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
  linarith [show (3 * a) ^ 2 = 9 * a ^ 2 by ring]

theorem scaled_budget_le_radius {ϖ nu4 error Θ X R : ℝ} (hϖ : 1 ≤ ϖ) (hTermNonneg9 : 0 ≤ nu4) (hNuLeThetaPowSeven : nu4 ≤ Θ ^ 7) (hOrderNonneg6 : 0 ≤ error)
    (hErrorUpper : error ≤ 1) (hΘ : 100 ≤ Θ) (hX : Θ ^ 8 ≤ X) (hR : ϖ * X ≤ R) : ϖ * (4 * nu4 + 4 * error + 2) + 4 ≤ R := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have hThetaPowSevenLower : (1 : ℝ) ≤ Θ ^ 7 := one_le_pow₀ (by linarith)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h1 : 4 * nu4 + 4 * error + 6 ≤ X := by linarith
  have h2 : ϖ * (4 * nu4 + 4 * error + 6) ≤ ϖ * X := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : ϖ * (4 * nu4 + 4 * error + 6) = ϖ * (4 * nu4 + 4 * error + 2) + 4 * ϖ := by ring
  linarith

theorem sum_le_T_sq {T scaleLimit nu4 error Θ : ℝ} (hT : 100 ≤ T) (hScaleLimitLeT : scaleLimit ≤ T) (hNuLeThetaPowSeven : nu4 ≤ Θ ^ 7) (hErrorUpper : error ≤ 1)
    (hThetaEighthBound : Θ ^ 8 ≤ T) (hΘ : 100 ≤ Θ) : scaleLimit + 4 * nu4 + 4 * error + 10 ≤ T ^ 2 := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h2 : 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
  rw [sq]; linarith

theorem weighted_sum_le_S {multiplier2 degreeZ V xOne2 xTwo2 T h S : ℝ} (hParamBound6 : 0 ≤ multiplier2) (hParamLeT : multiplier2 ≤ T) (hDz : degreeZ ≤ T ^ 14)
    (hV : V ≤ 9 * (h * T ^ 14)) (hXOneLeTSq : xOne2 ≤ T ^ 2) (hXTwoLeTPowThirteen : xTwo2 ≤ T ^ 13) (hT : 100 ≤ T) (hh : 1 ≤ h)
    (h0 : 0 ≤ 10 * degreeZ + V + xOne2 + xTwo2) (hS : 10 * (h * T ^ 16) ≤ S) : multiplier2 * (10 * degreeZ + V + xOne2 + xTwo2) ≤ S := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have a1 : T ^ 14 ≤ h * T ^ 14 := le_mul_of_one_le_left (by positivity) hh
  have a2 : T ^ 2 ≤ T ^ 14 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have a3 : T ^ 13 ≤ T ^ 14 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hBounds2 : 10 * degreeZ + V + xOne2 + xTwo2 ≤ 21 * (h * T ^ 14) := by linarith
  have h1 : multiplier2 * (10 * degreeZ + V + xOne2 + xTwo2) ≤ T * (21 * (h * T ^ 14)) := mul_le_mul hParamLeT hBounds2 h0 (by linarith)
  have h2 : 0 ≤ h * T ^ 15 := by positivity
  have h3 : 100 * (h * T ^ 15) ≤ T * (h * T ^ 15) := mul_le_mul_of_nonneg_right hT h2
  have e1 : T * (21 * (h * T ^ 14)) = 21 * (h * T ^ 15) := by ring
  have e2 : T * (h * T ^ 15) = h * T ^ 16 := by ring
  linarith

theorem sum_le_mul_theta_pow_eight {Θ X Y Z R' : ℝ} (hΘ : 100 ≤ Θ) (hX1 : 1 ≤ X) (hR : R' ≤ X) (hY : Y ≤ 3 * Θ)
    (hDataZ : Z ≤ Θ ^ 7) : 3 * R' + Y + Z + 1 ≤ X * Θ ^ 8 := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have hThetaPowSevenLower : Θ ≤ Θ ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have hPowerLe3 : 4 + 3 * Θ + Θ ^ 7 ≤ Θ ^ 8 := by linarith
  have hXMulSumLeXThetaPow : X * (4 + 3 * Θ + Θ ^ 7) ≤ X * Θ ^ 8 := mul_le_mul_of_nonneg_left hPowerLe3 (by linarith)
  have hOneMulSumLeXMulSum : 1 * (1 + 3 * Θ + Θ ^ 7) ≤ X * (1 + 3 * Θ + Θ ^ 7) :=
    mul_le_mul_of_nonneg_right hX1 (by positivity)
  nlinarith

theorem sum_of_errors_le_add_of_pow_bounds {degreeZ multiplier2 A B xOne2 xTwo2 T slack4 Θ : ℝ} (hDz : degreeZ ≤ T ^ 14) (hP : multiplier2 * A ≤ B)
    (hX1 : multiplier2 * xOne2 ≤ Θ * T ^ 2) (hX2 : multiplier2 * xTwo2 ≤ Θ * T ^ 13) (hXTwoLeTPowThirteen : xTwo2 ≤ T ^ 13) (hThetaBoundByT : Θ ≤ T)
    (hT : 100 ≤ T) (hTPowFifteenLeSlack : T ^ 15 ≤ slack4) : 10 * degreeZ + multiplier2 * (A + xOne2 + xTwo2) + xTwo2 ≤ B + slack4 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have a1 : Θ * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right hThetaBoundByT (by positivity)
  have a2 : Θ * T ^ 13 ≤ T * T ^ 13 := mul_le_mul_of_nonneg_right hThetaBoundByT (by positivity)
  have e1 : T * T ^ 2 = T ^ 3 := by ring
  have e2 : T * T ^ 13 = T ^ 14 := by ring
  have a3 : T ^ 3 ≤ T ^ 14 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hTThirteenthLeFourteenth : T ^ 13 ≤ T ^ 14 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hHundredMulTPowLeTMulTPow : 100 * T ^ 14 ≤ T * T ^ 14 := mul_le_mul_of_nonneg_right hT (by positivity)
  have hPowerEq2 : T * T ^ 14 = T ^ 15 := by ring
  have hMulSumExpand : multiplier2 * (A + xOne2 + xTwo2) = multiplier2 * A + multiplier2 * xOne2 + multiplier2 * xTwo2 := by ring
  have hTFourteenthNonneg : (0 : ℝ) ≤ T ^ 14 := by positivity
  linarith

theorem weighted_inv_error_le_neg_rpow {Θ T multiplier2 coefficient m ϖ : ℝ} (hΘ : 100 ≤ Θ) (hTPos4 : 0 < T) (hThetaBoundByT : (Θ ^ 4) ^ 50 ≤ T) (hParamBound6 : 0 ≤ multiplier2)
    (hCData : multiplier2 ≤ Θ) (hmLeTheta : m ≤ Θ) (hCentNonneg : 0 ≤ coefficient * (m + 1)) (hCoeffMulSuccLe : coefficient * (m + 1) ≤ Θ * (2 * Θ))
    (hVarpiPos : 0 < ϖ) (hϖ : T ≤ 3 * ϖ) :
    multiplier2 * (coefficient * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ) + (2 * (5 * m) + 3) * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
  have hInvTPos : 0 < T⁻¹ := inv_pos.mpr hTPos4
  have hOneDivPiLeThreeInvT : 1 / ϖ ≤ 3 * T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hVarpiPos hTPos4]; linarith
  have hReciprocalSumNonneg : 0 ≤ coefficient * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ := by
    have : 0 ≤ 1 / ϖ := by positivity
    have : 0 ≤ coefficient * (m + 1) * T⁻¹ := mul_nonneg hCentNonneg hInvTPos.le
    linarith
  have hErrorUpper : coefficient * (m + 1) * T⁻¹ ≤ Θ * (2 * Θ) * T⁻¹ := mul_le_mul_of_nonneg_right hCoeffMulSuccLe hInvTPos.le
  have hA : coefficient * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ ≤ (Θ * (2 * Θ) + 4) * T⁻¹ := by
    have e : (Θ * (2 * Θ) + 4) * T⁻¹ = Θ * (2 * Θ) * T⁻¹ + 4 * T⁻¹ := by ring
    linarith
  have h1 : multiplier2 * (coefficient * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ) ≤ Θ * ((Θ * (2 * Θ) + 4) * T⁻¹) :=
    mul_le_mul hCData hA hReciprocalSumNonneg (by linarith)
  have h2 : (2 * (5 * m) + 3) * T⁻¹ ≤ (10 * Θ + 3) * T⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hInvTPos.le
  have h3 : Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3) ≤ Θ ^ 4 := by
    have hHundredThetaCubeLe : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by positivity)
    have hThetaLeCube : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have e1 : Θ * (Θ * (2 * Θ) + 4) = 2 * Θ ^ 3 + 4 * Θ := by ring
    have e2 : Θ * Θ ^ 3 = Θ ^ 4 := by ring
    linarith
  have h4 : (Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3)) * T⁻¹ ≤ Θ ^ 4 * T⁻¹ :=
    mul_le_mul_of_nonneg_right h3 hInvTPos.le
  have hrp : Θ ^ 4 * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
    have hOneLeT5 : Θ ^ 4 ≤ T ^ (((50 : ℕ) : ℝ)⁻¹) :=
      calc Θ ^ 4 = ((Θ ^ 4) ^ 50) ^ (((50 : ℕ) : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
        _ ≤ T ^ (((50 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hThetaBoundByT (by positivity)
    have h2' : T ^ (((50 : ℕ) : ℝ)⁻¹) * T⁻¹ = T ^ (-(49 / 50 : ℝ)) := by
      rw [← Real.rpow_neg_one T, ← Real.rpow_add hTPos4]; norm_num
    rw [← h2']; exact mul_le_mul_of_nonneg_right hOneLeT5 hInvTPos.le
  have e : Θ * ((Θ * (2 * Θ) + 4) * T⁻¹) + (10 * Θ + 3) * T⁻¹ =
      (Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3)) * T⁻¹ := by ring
  linarith

end ZetaTheory.Base.BudgetInequalities
