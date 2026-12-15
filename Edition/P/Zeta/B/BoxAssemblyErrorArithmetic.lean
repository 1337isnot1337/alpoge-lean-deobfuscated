/- Reading edition
Proves numeric inequalities bounding logarithmic error sums by a constant times T³ and a
square-root error term by 4c(ε+1/T)√K, for parameters with δ equal to 1/T².
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section
namespace ZetaTheory.ParameterEstimates.BoxSumAssembly

theorem log_error_sum_le_cube {T supportedSet R nb δ S : ℝ} (hT : 100 ≤ T) (hc : 100 ≤ supportedSet) (hcPowLe : supportedSet ^ 10 ≤ T)
    (hR : 1 ≤ R) (hnb : 1 ≤ nb) (hProductBound32 : nb * R ≤ T) (hδ : δ = 1 / T ^ 2)
    (hS : S = nb * (supportedSet * R + 2 * δ)) :
    nb * (supportedSet * R * Real.log (2 * R / δ)) + nb * (supportedSet * S * Real.log (2 * S / δ)) ≤ supportedSet * T ^ 3 := by
  have hTPos5 : 0 < T := by linarith
  have hDeltaPos : 0 < δ := by rw [hδ]; positivity
  have hc0 : 0 ≤ supportedSet := by linarith
  have hnbNonneg : 0 ≤ nb := by linarith
  have hCardBetaLeT : nb ≤ T := by nlinarith
  have hCLeT : supportedSet ≤ T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hcPowLe
  have hDeltaMulTSqEqOne : δ * T ^ 2 = 1 := by rw [hδ]; field_simp
  have hCardBetaMulDelta : nb * δ ≤ 1 := by
    have : nb * δ ≤ T * δ := mul_le_mul_of_nonneg_right hCardBetaLeT hDeltaPos.le
    have h2 : T * δ ≤ 1 := by nlinarith
    linarith
  have hRS : R ≤ S := by
    rw [hS]
    have h1 : R ≤ supportedSet * R := by nlinarith
    have h2 : supportedSet * R ≤ nb * (supportedSet * R) := by nlinarith
    nlinarith
  have hS2 : S ≤ 2 * supportedSet * T := by
    rw [hS]
    have h1 : nb * (supportedSet * R) ≤ supportedSet * T := by nlinarith
    nlinarith
  have hS0 : 0 < S := by linarith
  have hOneLeTwoRDivDelta : 1 ≤ 2 * R / δ := by
    rw [le_div_iff₀ hDeltaPos]
    have : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; nlinarith
    linarith
  have hLogRRatioLeLogSRatio : Real.log (2 * R / δ) ≤ Real.log (2 * S / δ) :=
    Real.log_le_log (by linarith) (div_le_div_of_nonneg_right (by linarith) hDeltaPos.le)
  have hLogRadiusNonneg : 0 ≤ Real.log (2 * R / δ) := Real.log_nonneg hOneLeTwoRDivDelta
  have hLogSRatioNonneg : 0 ≤ Real.log (2 * S / δ) := le_trans hLogRadiusNonneg hLogRRatioLeLogSRatio
  have hx : 2 * S / δ ≤ T ^ 5 := by
    rw [div_le_iff₀ hDeltaPos]
    have h4 : 4 * supportedSet ≤ T ^ 2 := by nlinarith
    have e : T ^ 5 * δ = T ^ 3 := by
      have : T ^ 5 * δ = T ^ 3 * (δ * T ^ 2) := by ring
      rw [this, hDeltaMulTSqEqOne, mul_one]
    rw [e]
    nlinarith
  have hLogSRatioLeFiveLogT : Real.log (2 * S / δ) ≤ 5 * Real.log T := by
    have e : 5 * Real.log T = Real.log (T ^ 5) := by rw [Real.log_pow]; norm_num
    rw [e]
    exact Real.log_le_log (by positivity) hx
  have hSqrtTPos : 0 < √T := Real.sqrt_pos.mpr hTPos5
  have hLogTLeTwoSqrtT : Real.log T ≤ 2 * √T := by
    have e : Real.log T = 2 * Real.log √T := by
      rw [Real.log_sqrt hTPos5.le]; ring
    rw [e]
    have := Real.log_le_sub_one_of_pos hSqrtTPos
    linarith
  have hFortyMulCLeSqrtT : 40 * supportedSet ≤ √T := by
    rw [Real.le_sqrt (by positivity) hTPos5.le]
    have hSixteenHundredLeCPowEight : (1600 : ℝ) ≤ supportedSet ^ 8 := by
      have : (100 : ℝ) ^ 8 ≤ supportedSet ^ 8 := pow_le_pow_left₀ (by norm_num) hc 8
      nlinarith
    have e : supportedSet ^ 10 = supportedSet ^ 2 * supportedSet ^ 8 := by ring
    nlinarith [sq_nonneg supportedSet]
  have hLogSRatioLeTenSqrtT : Real.log (2 * S / δ) ≤ 10 * √T := by linarith
  have hA : nb * (supportedSet * R * Real.log (2 * R / δ)) ≤ nb * (supportedSet * S * Real.log (2 * S / δ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hRS hc0) hLogRRatioLeLogSRatio hLogRadiusNonneg
      (by positivity)) hnbNonneg
  have hB : nb * (supportedSet * S * Real.log (2 * S / δ)) ≤ T * (supportedSet * (2 * supportedSet * T) * (10 * √T)) :=
    mul_le_mul hCardBetaLeT (mul_le_mul (mul_le_mul_of_nonneg_left hS2 hc0) hLogSRatioLeTenSqrtT hLogSRatioNonneg (by positivity))
      (by positivity) hTPos5.le
  have hSqrtTMulSelf : √T * √T = T := Real.mul_self_sqrt hTPos5.le
  have hC : 2 * (T * (supportedSet * (2 * supportedSet * T) * (10 * √T))) ≤ supportedSet * T ^ 3 := by
    have e : 2 * (T * (supportedSet * (2 * supportedSet * T) * (10 * √T))) = supportedSet * T ^ 2 * ((40 * supportedSet) * √T) := by ring
    rw [e]
    have h1 : (40 * supportedSet) * √T ≤ √T * √T := mul_le_mul_of_nonneg_right hFortyMulCLeSqrtT hSqrtTPos.le
    rw [hSqrtTMulSelf] at h1
    have : supportedSet * T ^ 2 * ((40 * supportedSet) * √T) ≤ supportedSet * T ^ 2 * T :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  linarith

theorem sqrt_error_le_scaled {T supportedSet ε K nb δ energy2 : ℝ} (hT : 100 ≤ T) (hc : 100 ≤ supportedSet) (hε : 0 ≤ ε) (hK : 1 ≤ K)
    (hnbNonneg : 0 ≤ nb) (hCardBetaLeT : nb ≤ T) (hδ : δ = 1 / T ^ 2) (hEnergyNonneg : 0 ≤ energy2)
    (hS2 : energy2 ≤ 2 * (supportedSet + 1) ^ 2 * ε ^ 2 * K + 2 * nb * δ ^ 2) :
    √energy2 + nb * δ + 4 * nb * δ ≤ 4 * supportedSet * (ε + 1 / T) * √K := by
  have hTPos5 : 0 < T := by linarith
  set t : ℝ := 1 / T with ht
  have htPos : 0 < t := by positivity
  have htLeHundredth : t ≤ 1 / 100 := by rw [ht]; exact one_div_le_one_div_of_le (by norm_num) hT
  have hDeltaEqTSq : δ = t ^ 2 := by rw [hδ, ht]; ring
  have hNbMulTLeOne : nb * t ≤ 1 := by
    rw [ht, mul_one_div, div_le_one hTPos5]; exact hCardBetaLeT
  have hsK : 1 ≤ √K := by rw [Real.one_le_sqrt]; exact hK
  have hSqrtKSq : √K ^ 2 = K := Real.sq_sqrt (by linarith)
  have hCardBetaMulDelta : nb * δ ≤ t := by
    rw [hDeltaEqTSq]
    have : nb * t ^ 2 = (nb * t) * t := by ring
    rw [this]
    nlinarith
  have hNbDeltaSqLe : 2 * nb * δ ^ 2 ≤ 4 * t ^ 2 := by
    rw [hDeltaEqTSq]
    have e : 2 * nb * (t ^ 2) ^ 2 = 2 * (nb * t) * t ^ 3 := by ring
    rw [e]
    have h3 : t ^ 3 ≤ t ^ 2 := by nlinarith
    nlinarith [pow_pos htPos 3]
  have hsq : √energy2 ≤ 2 * supportedSet * ε * √K + 2 * t := by
    have hSquareBound : energy2 ≤ (2 * supportedSet * ε * √K + 2 * t) ^ 2 := by
      have e : (2 * supportedSet * ε * √K + 2 * t) ^ 2 =
          4 * supportedSet ^ 2 * ε ^ 2 * √K ^ 2 + 8 * supportedSet * ε * √K * t + 4 * t ^ 2 := by ring
      rw [hSqrtKSq] at e
      rw [e]
      have h1 : 2 * (supportedSet + 1) ^ 2 * ε ^ 2 * K ≤ 4 * supportedSet ^ 2 * ε ^ 2 * K := by
        have : 2 * (supportedSet + 1) ^ 2 ≤ 4 * supportedSet ^ 2 := by nlinarith
        have h0 : 0 ≤ ε ^ 2 * K := by positivity
        nlinarith
      have h2 : 0 ≤ 8 * supportedSet * ε * √K * t := by positivity
      linarith
    calc √energy2 ≤ √((2 * supportedSet * ε * √K + 2 * t) ^ 2) := Real.sqrt_le_sqrt hSquareBound
      _ = 2 * supportedSet * ε * √K + 2 * t := Real.sqrt_sq (by positivity)
  have hfin : 2 * supportedSet * ε * √K + 7 * t ≤ 4 * supportedSet * (ε + t) * √K := by
    have e : 4 * supportedSet * (ε + t) * √K = 4 * supportedSet * ε * √K + 4 * supportedSet * √K * t := by ring
    rw [e]
    have h1 : 0 ≤ 2 * supportedSet * ε * √K := by positivity
    have h2 : 7 * t ≤ 4 * supportedSet * √K * t := by
      have : (7 : ℝ) ≤ 4 * supportedSet * √K := by nlinarith
      nlinarith
    linarith
  linarith

end ZetaTheory.ParameterEstimates.BoxSumAssembly
