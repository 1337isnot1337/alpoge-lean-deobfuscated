/- Reading edition
Proves the explicit real inequality bounding the expanded budget expression by D − W +
Mβ(20εnz² + 9/z), given separation hypotheses between size, threshold and error
parameters.
-/

module

public import P.Zeta.P.ProfileFramesAndLiftedInputs

@[expose] public section

noncomputable section

namespace ZetaTheory.ResidueAssembly.BudgetArithmetic.SpecialisationStep2

set_option maxHeartbeats 800000 in
theorem total_error_le {C T S M β n z t L D W ε errTerm3 deviation o R Rx : ℝ} (hC : 0 < C) (hCS : C ≤ S) (hz : 10 ^ 6 ≤ z)
    (hzLeS : z ≤ S) (hST : S ^ 40 ≤ T) (hTPowLe14 : T ^ 4 ≤ β) (hM1 : 1 ≤ M) (hn1 : 1 ≤ n) (hnz : n ≤ z)
    (hScalarCondition : 0 ≤ t) (ht : t ≤ 2 * n * β) (hLNonneg5 : 0 ≤ L) (hL : L ≤ 2 * z) (hW : 0 ≤ W) (hε0 : 0 ≤ ε) (hkAux4 : ε ≤ 1)
    (hONonneg : 0 ≤ o) (ho : o ≤ (S ^ 10)⁻¹)
    (hErrLe7 : errTerm3 ≤ 100 * M / Real.sqrt T + ε * Real.sqrt M * Real.sqrt (3 * z * M))
    (hDevNonneg : 0 ≤ deviation) (hDevLe : deviation ≤ Real.sqrt (M * (z + 1)) + ε * Real.sqrt M)
    (hR1 : 1 ≤ R) (hRxNonneg : 0 ≤ Rx) (hCubeBound4 : 2 * (R + Rx + 4) ≤ 4 * T ^ 2) :
    D - (W - L * (2 * M * β / z ^ 2 + M * β / S ^ 2 + ε * Real.sqrt M * t * Real.sqrt (3 * z * M))) +
        t * L * (errTerm3 + deviation ^ 2 / (2 * S ^ 10)) + C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) +
        S ^ 10 * (2000 * (Real.sqrt (3 * z * M) + 1)) +
        2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T) ≤
      D - W + M * β * (20 * ε * n * z ^ 2 + 9 / z) := by
  have hZPos : 0 < z := by linarith
  have hz' : z ≠ 0 := hZPos.ne'
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hS' : S ≠ 0 := hS0.ne'
  have hSTenthPos : 0 < S ^ 10 := pow_pos hS0 10
  have hOneLeSFortieth : 1 ≤ S ^ 40 := one_le_pow₀ hS1
  have hOneLeT : 1 ≤ T := le_trans hOneLeSFortieth hST
  have hTPos : 0 < T := by linarith
  have hOneLeTFourth : 1 ≤ T ^ 4 := one_le_pow₀ hOneLeT
  have hBetaPos : 0 < β := by linarith
  have hMPos : 0 < M := by linarith
  have hNPos : 0 < n := by linarith
  have hB0 : 0 < M * β := mul_pos hMPos hBetaPos
  have hu0 : 0 ≤ M * β / z := div_nonneg hB0.le hZPos.le
  have hEpsNZSqMBetaNonneg : 0 ≤ ε * n * z ^ 2 * (M * β) := by
    have := mul_nonneg (mul_nonneg hε0 hNPos.le) (sq_nonneg z)
    exact mul_nonneg this hB0.le
  have hTLNonneg : 0 ≤ t * L := mul_nonneg hScalarCondition hLNonneg5
  have h4 : 0 ≤ 4 * n * β * z := by
    have := mul_nonneg (mul_nonneg hNPos.le hBetaPos.le) hZPos.le
    linarith
  have hTLLeFourNBetaZ : t * L ≤ 4 * n * β * z := by
    have := mul_le_mul ht hL hLNonneg5 (by linarith)
    linarith
  have hZSqLe : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hZPos.le hzLeS 2
  have hSqrtLe9 : Real.sqrt (3 * z) ≤ z := by
    calc Real.sqrt (3 * z) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = z := Real.sqrt_sq hZPos.le
  have hSqrtNonneg5 : 0 ≤ Real.sqrt (3 * z) := Real.sqrt_nonneg _
  have hSqrtMLeM : Real.sqrt M ≤ M := by
    calc Real.sqrt M ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq hMPos.le
  have hsplit : Real.sqrt (3 * z * M) = Real.sqrt (3 * z) * Real.sqrt M := by
    rw [Real.sqrt_mul (by linarith)]
  have hQ : Real.sqrt M * Real.sqrt (3 * z * M) = M * Real.sqrt (3 * z) := by
    rw [hsplit, mul_comm (Real.sqrt (3 * z)), ← mul_assoc, Real.mul_self_sqrt hMPos.le]
  have hSqrtThreeZMNonneg : 0 ≤ Real.sqrt (3 * z * M) := Real.sqrt_nonneg _
  have hSqrtMLe : Real.sqrt (3 * z * M) ≤ z * M := by
    rw [hsplit]
    exact mul_le_mul hSqrtLe9 hSqrtMLeM (Real.sqrt_nonneg _) hZPos.le
  have H1 : L * (2 * M * β / z ^ 2) ≤ 4 * (M * β / z) := by
    calc L * (2 * M * β / z ^ 2) ≤ 2 * z * (2 * M * β / z ^ 2) :=
          mul_le_mul_of_nonneg_right hL (div_nonneg (by linarith) (sq_nonneg z))
      _ = 4 * (M * β / z) := by field_simp <;> ring
  have H2 : L * (M * β / S ^ 2) ≤ 2 * (M * β / z) := by
    calc L * (M * β / S ^ 2) ≤ 2 * z * (M * β / S ^ 2) :=
          mul_le_mul_of_nonneg_right hL (div_nonneg hB0.le (sq_nonneg S))
      _ = 2 * (M * β / z) * (z ^ 2 / S ^ 2) := by field_simp <;> ring
      _ ≤ 2 * (M * β / z) * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hZSqLe (sq_nonneg S)) (by linarith)
      _ = 2 * (M * β / z) := mul_one _
  have hLEpsProductBound : L * (ε * Real.sqrt M * t * Real.sqrt (3 * z * M)) ≤ 4 * ε * n * z ^ 2 * (M * β) := by
    have hEpsMSqrtLeEpsMZ : ε * (M * Real.sqrt (3 * z)) ≤ ε * (M * z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSqrtLe9 hMPos.le) hε0
    have hProductLe := mul_le_mul hTLLeFourNBetaZ hEpsMSqrtLeEpsMZ (mul_nonneg hε0 (mul_nonneg hMPos.le hSqrtNonneg5)) h4
    have e : L * (ε * Real.sqrt M * t * Real.sqrt (3 * z * M)) = t * L * (ε * (Real.sqrt M * Real.sqrt (3 * z * M))) := by ring
    rw [e, hQ]
    linarith
  have hTLProductSplit : t * L * errTerm3 ≤ t * L * (100 * M / Real.sqrt T) + t * L * (ε * Real.sqrt M * Real.sqrt (3 * z * M)) := by
    have := mul_le_mul_of_nonneg_left hErrLe7 hTLNonneg
    linarith
  have hSTwentiethLeSqrtT : S ^ 20 ≤ Real.sqrt T := by
    calc S ^ 20 = Real.sqrt ((S ^ 20) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt (by
          calc (S ^ 20) ^ 2 = S ^ 40 := by ring
            _ ≤ T := hST)
  have hZFourthLeSTwentieth : z ^ 4 ≤ S ^ 20 := by
    have h1 : z ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ hZPos.le hzLeS 4
    have h2 : S ^ 4 ≤ S ^ 20 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hNZSqLe : n * z ^ 2 ≤ z ^ 3 := by
    have := mul_le_mul_of_nonneg_right hnz (sq_nonneg z)
    linarith
  have hZCubeLeFourth2 : 800 * z ^ 3 ≤ z ^ 4 := by
    have := mul_le_mul_of_nonneg_right (show (800 : ℝ) ≤ z by linarith) (pow_nonneg hZPos.le 3)
    linarith
  have hSqrtTPos : 0 < Real.sqrt T := Real.sqrt_pos.2 hTPos
  have hTLBound : t * L * (100 * M / Real.sqrt T) ≤ 1 / 2 * (M * β / z) := by
    calc t * L * (100 * M / Real.sqrt T) ≤ 4 * n * β * z * (100 * M / Real.sqrt T) :=
          mul_le_mul_of_nonneg_right hTLLeFourNBetaZ (div_nonneg (by linarith) hSqrtTPos.le)
      _ = M * β / z * (400 * n * z ^ 2 / Real.sqrt T) := by field_simp <;> ring
      _ ≤ M * β / z * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hu0
          rw [div_le_iff₀ hSqrtTPos]
          linarith
      _ = 1 / 2 * (M * β / z) := by ring
  have hw : Real.sqrt (z + 1) ≤ z := by
    calc Real.sqrt (z + 1) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = z := Real.sqrt_sq hZPos.le
  have hw0 : 0 ≤ Real.sqrt (z + 1) := Real.sqrt_nonneg _
  have hSqrtZAddOneSq : Real.sqrt (z + 1) ^ 2 = z + 1 := Real.sq_sqrt (by linarith)
  have hYBoundLeSqrtProd : deviation ≤ Real.sqrt M * (Real.sqrt (z + 1) + 1) := by
    rw [Real.sqrt_mul hMPos.le] at hDevLe
    have := mul_le_of_le_one_left (Real.sqrt_nonneg M) hkAux4
    linarith
  have hYBoundSqLe : deviation ^ 2 ≤ 4 * z * M := by
    have h1 := pow_le_pow_left₀ hDevNonneg hYBoundLeSqrtProd 2
    rw [mul_pow, Real.sq_sqrt hMPos.le] at h1
    have h2 : (Real.sqrt (z + 1) + 1) ^ 2 ≤ 4 * z := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hMPos.le
    linarith
  have hNZCubeLe : 16 * n * z ^ 3 ≤ S ^ 9 := by
    have h1 := mul_le_mul_of_nonneg_right hnz (pow_nonneg hZPos.le 3)
    have h2 := mul_le_mul_of_nonneg_right (show (16 : ℝ) ≤ z by linarith) (pow_nonneg hZPos.le 4)
    have h3 : z ^ 5 ≤ S ^ 5 := pow_le_pow_left₀ hZPos.le hzLeS 5
    have h4 : S ^ 5 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hS9LeS10 : S ^ 9 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
  have hTLYSqLeHalf : t * L * (deviation ^ 2 / (2 * S ^ 10)) ≤ 1 / 2 * (M * β / z) := by
    calc t * L * (deviation ^ 2 / (2 * S ^ 10)) ≤ 4 * n * β * z * (4 * z * M / (2 * S ^ 10)) :=
          mul_le_mul hTLLeFourNBetaZ (div_le_div_of_nonneg_right hYBoundSqLe (by positivity))
            (div_nonneg (sq_nonneg deviation) (by positivity)) h4
      _ = M * β / z * (8 * n * z ^ 3 / S ^ 10) := by field_simp <;> ring
      _ ≤ M * β / z * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hu0
          rw [div_le_iff₀ hSTenthPos]
          linarith
      _ = 1 / 2 * (M * β / z) := by ring
  have hOAddInvTLe : o + 1 / T ≤ 2 / S ^ 10 := by
    have h1 : S ^ 10 ≤ T := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hST
    have h2 : 1 / T ≤ 1 / S ^ 10 := one_div_le_one_div_of_le hSTenthPos h1
    rw [inv_eq_one_div] at ho
    calc o + 1 / T ≤ 1 / S ^ 10 + 1 / S ^ 10 := add_le_add ho h2
      _ = 2 / S ^ 10 := by ring
  have hONonnegT : 0 ≤ o + 1 / T := by positivity
  have hCTLErrorLeHalf : C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) ≤ 1 / 2 * (M * β / z) := by
    have a1 : C * (t * L) ≤ S * (4 * n * β * z) := mul_le_mul hCS hTLLeFourNBetaZ hTLNonneg hS0.le
    have a2 := mul_le_mul a1 hOAddInvTLe hONonnegT (mul_nonneg hS0.le h4)
    have a3 := mul_le_mul a2 hSqrtMLe hSqrtThreeZMNonneg (mul_nonneg (mul_nonneg hS0.le h4) (by positivity))
    have e : S * (4 * n * β * z) * (2 / S ^ 10) * (z * M) = M * β / z * (8 * n * z ^ 3 / S ^ 9) := by
      field_simp <;> ring
    have hMBetaRatioMulLeHalf : M * β / z * (8 * n * z ^ 3 / S ^ 9) ≤ M * β / z * (1 / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0
      rw [div_le_iff₀ (pow_pos hS0 9)]
      linarith
    have e2 : C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) = C * (t * L) * (o + 1 / T) * Real.sqrt (3 * z * M) := by ring
    rw [e2]
    linarith
  have hZSqSTenthLeBeta : 8000 * z ^ 2 * S ^ 10 ≤ β := by
    have h1 := mul_le_mul_of_nonneg_right (show (8000 : ℝ) ≤ z by linarith) (sq_nonneg z)
    have h2 : z ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ hZPos.le hzLeS 3
    have h3 : S ^ 13 ≤ S ^ 160 := pow_le_pow_right₀ hS1 (by norm_num)
    have h4 : S ^ 160 ≤ T ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hST 4
      calc S ^ 160 = (S ^ 40) ^ 4 := by ring
        _ ≤ T ^ 4 := this
    have h5 := mul_le_mul_of_nonneg_right (show 8000 * z ^ 2 ≤ S ^ 3 by linarith) (pow_nonneg hS0.le 10)
    have e : S ^ 3 * S ^ 10 = S ^ 13 := by ring
    linarith
  have hSTenthSqrtLeHalf : S ^ 10 * (2000 * (Real.sqrt (3 * z * M) + 1)) ≤ 1 / 2 * (M * β / z) := by
    have h1 : Real.sqrt (3 * z * M) + 1 ≤ 2 * z * M := by
      have : 1 ≤ z * M := one_le_mul_of_one_le_of_one_le (by linarith) hM1
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2000 * S ^ 10 by positivity)
    have h3 : 1 / 2 * (M * β / z) = M * β / (2 * z) := by field_simp
    rw [h3, le_div_iff₀ (by linarith)]
    have h4 := mul_le_mul_of_nonneg_left hZSqSTenthLeBeta hMPos.le
    have h5 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 * z by linarith)
    linarith
  have hRadiusSumPos : 0 < R + Rx + 4 := by linarith
  have hRadiusSumLeTwoTSq : R + Rx + 4 ≤ 2 * T ^ 2 := by linarith
  have hSixtyFourLe : 64 ≤ T := by
    have h1 : z ^ 2 ≤ S ^ 40 := le_trans hZSqLe (pow_le_pow_right₀ hS1 (by norm_num))
    have := mul_le_mul hz hz (by norm_num) hZPos.le
    linarith
  have hLogRadiusLeFourT : Real.log (32 * (R + Rx + 4) * T) ≤ 4 * T := by
    have h1 : 32 * (R + Rx + 4) * T ≤ T ^ 4 := by
      have := mul_le_mul_of_nonneg_right hRadiusSumLeTwoTSq hTPos.le
      have h2 := mul_le_mul_of_nonneg_right hSixtyFourLe (pow_nonneg hTPos.le 3)
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos hTPos
    push_cast at h2
    linarith
  have hLogRadiusNonneg : 0 ≤ Real.log (32 * (R + Rx + 4) * T) :=
    Real.log_nonneg (by
      have := mul_le_mul (show (1 : ℝ) ≤ 32 * (R + Rx + 4) by linarith) hOneLeT zero_le_one (by linarith)
      linarith)
  have hRadiusLogLeHalf : 2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T) ≤ 1 / 2 * (M * β / z) := by
    have h1 := mul_le_mul hRadiusSumLeTwoTSq hLogRadiusLeFourT hLogRadiusNonneg (by positivity)
    have hScaledZLeT : 32000 * z ≤ T := by
      have h2 : z ^ 2 ≤ S ^ 40 := le_trans hZSqLe (pow_le_pow_right₀ hS1 (by norm_num))
      have := mul_le_mul_of_nonneg_right (show (32000 : ℝ) ≤ z by linarith) hZPos.le
      linarith
    have h3 : 1 / 2 * (M * β / z) = M * β / (2 * z) := by field_simp
    rw [h3, le_div_iff₀ (by linarith)]
    have h4 := mul_le_mul_of_nonneg_right hScaledZLeT (pow_nonneg hTPos.le 3)
    have h5 := le_mul_of_one_le_left hBetaPos.le hM1
    have hMulZLe := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ z by linarith)
    linarith
  have hMBetaExpand : M * β * (20 * ε * n * z ^ 2 + 9 / z) = 20 * (ε * n * z ^ 2 * (M * β)) + 9 * (M * β / z) := by
    field_simp
  linarith

end ZetaTheory.ResidueAssembly.BudgetArithmetic.SpecialisationStep2

end
