/- Reading edition
Combines energy gap, square root, and auxiliary error estimates to obtain logarithmically
weighted bounds with constants absorbed into powers of Θ.
-/

module

public import P.Zeta.Q.QuadraticGapAndRootEstimates

@[expose] public section

namespace ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2.SplitSlopeEstimates

theorem log_mul_quadratic_gap_le {k : ℕ} (hk : 1 ≤ k) {c cN : ℕ} {t h η ϖ ε errorTerm11 Θ M m S S' η' gramDefect A errorFactor a : ℝ}
    (ht : 0 < t) (hhNonneg2 : 0 ≤ h) (hhk : 16 * h ≤ k * t) (hVarpiNonneg2 : 0 ≤ ϖ) (hVarpiLeOne : ϖ ≤ 1) (hε0 : 0 ≤ ε)
    (hkAux4 : ε ≤ 1) (hoOneNonneg : 0 ≤ errorTerm11) (hErrorLeOne : errorTerm11 ≤ 1) (hEtaPos2 : 0 < η) (hEtaLe : η ≤ 1) (hOneLeTheta5 : 1 ≤ Θ)
    (hThetaPowLe12 : 10 ^ 8 * Θ ^ (cN + 1) ≤ Θ ^ c) (hM1 : 1 ≤ M) (hmLeTheta : m ≤ Θ) (hA1 : 1 / 2 ≤ A) (hDeltaMap2 : 0 ≤ errorFactor)
    (hOneLeA3 : 1 ≤ a) (hALeTwo2 : a ≤ 2) (hEtaNonneg8 : 0 ≤ η')
    (hStepLeEta : k * t * (Real.sqrt S' - (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11)) *
      Real.sqrt M) ≤ η')
    (hBoundLe : gramDefect ≤ (k * (t * (Real.sqrt S + (ε + 2 * ϖ + errorTerm11) * Real.sqrt M)) - η') * η' +
      (k * (t * (Real.sqrt S + (ε + 2 * ϖ + errorTerm11) * Real.sqrt M)) - η') ^ 2 / (2 * k))
    (hSqrtRatio : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') (hle : Real.sqrt S' ≤ Real.sqrt S) (hSLe9 : S ≤ m * M)
    (hGapLe2 : k * t * (S - S') / 2 ≤ A * h * errorFactor + 2 * h * η * M) :
    Real.log a * gramDefect ≤ k * t * (A * h * errorFactor * Real.log a) +
      k * t * (M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11))) / 2 := by
  have hOneLeK10 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKtPos : (0 : ℝ) < k * t := mul_pos (by linarith) ht
  have hThetaNonneg11 : (0 : ℝ) < Θ := by linarith
  have hVarpiLeSqrt : ϖ ≤ Real.sqrt ϖ := self_le_sqrt_of_unit_interval hVarpiNonneg2 hVarpiLeOne
  have hErrorLeSqrt : errorTerm11 ≤ Real.sqrt errorTerm11 := self_le_sqrt_of_unit_interval hoOneNonneg hErrorLeOne
  have hEtaLeFourthRoot : η ≤ η ^ (1 / 4 : ℝ) := by
    have e := Real.rpow_le_rpow_of_exponent_ge hEtaPos2 hEtaLe (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at e
  have hEtaQuarterNonneg : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hEtaPos2.le _
  have hSqrtVarpiNonneg := Real.sqrt_nonneg ϖ
  have hso := Real.sqrt_nonneg errorTerm11
  set E := ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11 with hEDef12
  have hENonneg : 0 ≤ E := by rw [hEDef12]; linarith
  have hMNonneg12 : (0 : ℝ) ≤ M := by linarith
  have hSqrtMNonneg := Real.sqrt_nonneg M
  have hSqrtMulSelf3 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hMNonneg12
  have hErrorMulSqrtMNonneg : 0 ≤ (ε + 2 * ϖ + errorTerm11) * Real.sqrt M := mul_nonneg (by linarith) hSqrtMNonneg
  have hOneLeThetaPow2 : (1 : ℝ) ≤ Θ ^ cN := one_le_pow₀ hOneLeTheta5
  have hScaledErrorNonneg2 : 0 ≤ (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11)) * Real.sqrt M := by
    apply mul_nonneg _ hSqrtMNonneg
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Θ ^ cN)
      (by linarith : 0 ≤ Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11)
    linarith
  have hAuxSumNonneg : 0 ≤ A * h * errorFactor + 2 * h * η * M := by
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ A) hhNonneg2) hDeltaMap2
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hhNonneg2) hEtaPos2.le) hMNonneg12
    linarith
  have hCombinedEstimate := gram_defect_upper_bound hk ht.le hErrorMulSqrtMNonneg hScaledErrorNonneg2 hEtaNonneg8 hStepLeEta hBoundLe hSqrtRatio hle hGapLe2 hAuxSumNonneg
  have hSqrtSLeThetaSqrtM : Real.sqrt S ≤ Θ * Real.sqrt M := by
    have e1 : Real.sqrt S ≤ Real.sqrt (Θ * M) :=
      Real.sqrt_le_sqrt (le_trans hSLe9 (mul_le_mul_of_nonneg_right hmLeTheta hMNonneg12))
    rw [Real.sqrt_mul hThetaNonneg11.le] at e1
    exact le_trans e1 (mul_le_mul_of_nonneg_right (sqrt_le_self_of_one_le3 hOneLeTheta5) hSqrtMNonneg)
  have hCombinedErrorBound : (ε + 2 * ϖ + errorTerm11) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11)) * Real.sqrt M ≤
      3 * Θ ^ cN * Real.sqrt M * E := by
    have one_le_I_two : Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11) ≤ Θ ^ cN * E :=
      mul_le_mul_of_nonneg_left (by rw [hEDef12]; linarith) (by linarith)
    have alpha_add_three_le_two_pow_I_two := mul_le_mul_of_nonneg_right hOneLeThetaPow2 hENonneg
    have hSumLe35 : ε + 2 * ϖ + errorTerm11 + ε ≤ 2 * E := by rw [hEDef12]; linarith
    have hErrSqLe : ε + 2 * ϖ + errorTerm11 + (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11)) ≤
        3 * Θ ^ cN * E := by linarith
    have hScaledLe12 := mul_le_mul_of_nonneg_right hErrSqLe hSqrtMNonneg
    linarith
  have hErrorSqBound : ((ε + 2 * ϖ + errorTerm11) * Real.sqrt M) ^ 2 ≤ 8 * (E * M) := by
    have e : ((ε + 2 * ϖ + errorTerm11) * Real.sqrt M) ^ 2 = (ε + 2 * ϖ + errorTerm11) ^ 2 * M := by
      rw [mul_pow, Real.sq_sqrt hMNonneg12]
    rw [e]
    have i0 : 0 ≤ ε + 2 * ϖ + errorTerm11 := by linarith
    have one_le_I_two : ε + 2 * ϖ + errorTerm11 ≤ 4 := by linarith
    have alpha_add_three_le_two_pow_I_two : ε + 2 * ϖ + errorTerm11 ≤ 2 * E := by rw [hEDef12]; linarith
    have hSumLe35 := mul_le_mul_of_nonneg_left one_le_I_two i0
    have hErrSqLe : (ε + 2 * ϖ + errorTerm11) ^ 2 ≤ 8 * E := by linarith
    have hScaledLe12 := mul_le_mul_of_nonneg_right hErrSqLe hMNonneg12
    linarith
  have hG : Real.sqrt S * ((ε + 2 * ϖ + errorTerm11) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11)) * Real.sqrt M) +
      ((ε + 2 * ϖ + errorTerm11) * Real.sqrt M) ^ 2 / 2 ≤ 7 * Θ ^ (cN + 1) * (M * E) := by
    have one_le_I_two := mul_le_mul hSqrtSLeThetaSqrtM hCombinedErrorBound (add_nonneg hErrorMulSqrtMNonneg hScaledErrorNonneg2) (mul_nonneg hThetaNonneg11.le hSqrtMNonneg)
    have e1 : Θ * Real.sqrt M * (3 * Θ ^ cN * Real.sqrt M * E) = 3 * Θ ^ (cN + 1) * (M * E) := by
      calc _ = 3 * (Θ ^ cN * Θ) * (Real.sqrt M * Real.sqrt M) * E := by ring
        _ = _ := by rw [hSqrtMulSelf3, ← pow_succ]; ring
    have alpha_add_three_le_two_pow_I_two := mul_le_mul_of_nonneg_right (one_le_pow₀ hOneLeTheta5 : (1 : ℝ) ≤ Θ ^ (cN + 1)) (mul_nonneg hMNonneg12 hENonneg)
    linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have hLogANonneg : 0 ≤ Real.log a := Real.log_nonneg hOneLeA3
  have hLogALeOne : Real.log a ≤ 1 := by
    have e1 := Real.log_le_sub_one_of_pos ha0
    linarith
  generalize hTotalEq : Real.sqrt S * ((ε + 2 * ϖ + errorTerm11) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11)) * Real.sqrt M) +
      ((ε + 2 * ϖ + errorTerm11) * Real.sqrt M) ^ 2 / 2 = G at hCombinedEstimate hG
  have hGNonneg : 0 ≤ G := by
    rw [← hTotalEq]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg S) (add_nonneg hErrorMulSqrtMNonneg hScaledErrorNonneg2)) (div_nonneg (sq_nonneg _) (by norm_num))
  have hKtSqNonneg : 0 ≤ ((k : ℝ) * t) ^ 2 := sq_nonneg _
  have s1 := mul_le_mul_of_nonneg_left hCombinedEstimate hLogANonneg
  have hEtaTermNonneg : 0 ≤ 2 * h * η * M := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hhNonneg2) hEtaPos2.le) hMNonneg12
  have s2 : Real.log a * (k * t * (2 * h * η * M) + (k * t) ^ 2 * G) ≤
      k * t * (2 * h * η * M) + (k * t) ^ 2 * G :=
    mul_le_of_le_one_left (add_nonneg (mul_nonneg hKtPos.le hEtaTermNonneg) (mul_nonneg hKtSqNonneg hGNonneg)) hLogALeOne
  have e1 : Real.log a * (k * t * (A * h * errorFactor + 2 * h * η * M) + (k * t) ^ 2 * G) =
      k * t * (A * h * errorFactor * Real.log a) + Real.log a * (k * t * (2 * h * η * M) + (k * t) ^ 2 * G) := by
    ring
  have hHEtaLeHE : h * η ≤ h * E := mul_le_mul_of_nonneg_left (le_trans hEtaLeFourthRoot (by rw [hEDef12]; linarith)) hhNonneg2
  have hScaledEtaTermLe : 16 * (2 * h * η * M) ≤ 2 * (k * t) * (E * M) := by
    have f1 := mul_le_mul_of_nonneg_right hHEtaLeHE hMNonneg12
    have f2 := mul_le_mul_of_nonneg_right hhk (mul_nonneg hENonneg hMNonneg12)
    linarith
  have hKtSqMulGBound := mul_le_mul_of_nonneg_left hG hKtSqNonneg
  have hThetaPowSumLeHalf : 7 * Θ ^ (cN + 1) + 1 / 8 ≤ Θ ^ c / 2 := by
    have hOneLeThetaPowSucc : (1 : ℝ) ≤ Θ ^ (cN + 1) := one_le_pow₀ hOneLeTheta5
    linarith
  have hScaledThetaPowBound := mul_le_mul_of_nonneg_left hThetaPowSumLeHalf (mul_nonneg hKtSqNonneg (mul_nonneg hMNonneg12 hENonneg))
  have hKtMulBound := mul_le_mul_of_nonneg_left hScaledEtaTermLe hKtPos.le
  linarith

theorem weighted_auxiliary_error_le {k : ℕ} (hk : 1 ≤ k) {scaleExponent3 : ℕ} {t h M Θ w o deltaR ε ϖ T V E : ℝ} (ht : 0 < t)
    (hhNonneg2 : 0 ≤ h) (hM1 : 1 ≤ M) (hOneLeTheta5 : 1 ≤ Θ) (hkLeT2 : (k : ℝ) ≤ t) (hw0 : 0 ≤ w) (hV0 : 0 ≤ V) (hErrorNonneg18 : 0 ≤ o) (hDeltaLower3 : 0 ≤ deltaR)
    (hOLe3 : o + 3 * deltaR ≤ 4 * V) (hInvTLe7 : 20 / T ≤ 20 * V) (hErrorEstimate2 : ε + 9 * ϖ ≤ 9 * E) (hENonneg : 0 ≤ E)
    (hWBound17 : k * Real.sqrt M * w ≤
      Real.sqrt (Θ ^ scaleExponent3) * M * (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * V))) :
    k * Real.sqrt M * (t * (o + 3 * deltaR) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M + w + 1) ≤
      Θ ^ scaleExponent3 * (M * (9 * (k * t * E) + 5 * t + Real.sqrt (k * (k * t) * h * ϖ) + 26 * ((k * t + h) * V))) := by
  have hOneLeK10 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hMNonneg12 : (0 : ℝ) ≤ M := by linarith
  have hSqrtMNonneg := Real.sqrt_nonneg M
  have hSqrtMulSelf3 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hMNonneg12
  have hSqrtMLeM : Real.sqrt M ≤ M := sqrt_le_self_of_one_le3 hM1
  have hOneLeThetaOffset : (1 : ℝ) ≤ Θ ^ scaleExponent3 := one_le_pow₀ hOneLeTheta5
  have hKtPos : (0 : ℝ) ≤ k * t := by positivity
  have hKtVLe : (k : ℝ) * t * V ≤ (k * t + h) * V := by
    have := mul_nonneg hhNonneg2 hV0
    have e : ((k : ℝ) * t + h) * V = k * t * V + h * V := by ring
    linarith
  have hMulBound12 := mul_le_mul hSqrtMLeM hOLe3 (by linarith) hMNonneg12
  have one_le_I_two := mul_le_mul_of_nonneg_left hMulBound12 hKtPos
  have alpha_add_three_le_two_pow_I_two := mul_le_mul hkLeT2 hSqrtMLeM hSqrtMNonneg ht.le
  have hSumLe35 : (k : ℝ) * Real.sqrt M * (t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M) =
      k * t * M * (ε + 9 * ϖ + 20 / T) := by
    calc _ = k * t * (Real.sqrt M * Real.sqrt M) * (ε + 9 * ϖ + 20 / T) := by ring
      _ = _ := by rw [hSqrtMulSelf3]
  have hErrSqLe : ε + 9 * ϖ + 20 / T ≤ 9 * E + 20 * V := by linarith
  have hScaledLe12 := mul_le_mul_of_nonneg_left hErrSqLe (mul_nonneg hKtPos hMNonneg12)
  have hMMulBound := mul_le_mul_of_nonneg_left hKtVLe hMNonneg12
  have e : (k : ℝ) * Real.sqrt M * (t * (o + 3 * deltaR) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M + w + 1) =
      k * t * (Real.sqrt M * (o + 3 * deltaR)) + 4 * (k * Real.sqrt M) +
        k * Real.sqrt M * (t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M) + k * Real.sqrt M * w + k * Real.sqrt M := by
    ring
  have hsq : Real.sqrt (Θ ^ scaleExponent3) ≤ Θ ^ scaleExponent3 := sqrt_le_self_of_one_le3 hOneLeThetaOffset
  have hPowNonneg6 := Real.sqrt_nonneg ((k : ℝ) * (k * t) * h * ϖ)
  have hScaledTermNonneg : 0 ≤ ((k : ℝ) * t + h) * V := mul_nonneg (by positivity) hV0
  have hnn : 0 ≤ M * (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * V)) :=
    mul_nonneg hMNonneg12 (by linarith)
  have hSqMulBound := mul_le_mul_of_nonneg_right hsq hnn
  have hWeightedSumNonneg : 0 ≤ M * (9 * (k * t * E) + 5 * t + 24 * ((k * t + h) * V)) :=
    mul_nonneg hMNonneg12 (by have := mul_nonneg hKtPos hENonneg; linarith)
  have hWeightedSumLeScaled := mul_le_mul_of_nonneg_right hOneLeThetaOffset hWeightedSumNonneg
  linarith

theorem combined_truncation_error_le {k : ℕ} (hk : 1 ≤ k) {c scaleExponent3 : ℕ} {t Θ M R₀ L Y err scale18 b w E extraTerm tailTerm : ℝ} (ht : 0 < t)
    (hThetaNonneg11 : 0 < Θ) (hMNonneg12 : 0 ≤ M) (hR₀ : 0 ≤ R₀) (hLNonneg11 : 0 ≤ L) (hYNonneg : 0 ≤ Y) (hw0 : 0 ≤ w)
    (he₁ : Real.sqrt err / scale18 ≤ w) (he₂ : err / (scale18 * b) ≤ w) (hbLe3 : b ≤ w + 1)
    (hτ : R₀ * k ^ 2 * L ≤ 414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t)
    (hMainBound9 : k * Real.sqrt M * (Y + w + 1) ≤ Θ ^ scaleExponent3 * (M * (9 * (k * t * E) + 5 * t + extraTerm + 26 * tailTerm)))
    (hENonneg : 0 ≤ E) (hPowNonneg6 : 0 ≤ extraTerm) (hScaledTermNonneg : 0 ≤ tailTerm) (hThetaPowLe12 : 10 ^ 8 * Θ ^ (scaleExponent3 + 3) ≤ Θ ^ c) :
    12 * R₀ * k ^ 2 * L * (2 * (Y + Real.sqrt err / scale18) + b) + 4 * R₀ * k ^ 2 * L * err / (scale18 * b) ≤
      k * t * (Θ ^ c * (M * (k * t * E / 2 + t / 2 + extraTerm + tailTerm))) := by
  have hOneLeK10 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKtPos : (0 : ℝ) < k * t := mul_pos (by linarith) ht
  have hTauEstimate := weighted_error_le_mul_tau hR₀ hLNonneg11 hYNonneg hw0 he₁ he₂ hbLe3 hτ
  have hDivReassoc : 4 * R₀ * k ^ 2 * L * err / (scale18 * b) = 4 * R₀ * k ^ 2 * L * (err / (scale18 * b)) := by ring
  have hKtENonneg : 0 ≤ (k : ℝ) * t * E := mul_nonneg hKtPos.le hENonneg
  have hMHalfSumNonneg : 0 ≤ M * (k * t * E / 2 + t / 2 + extraTerm + tailTerm) := mul_nonneg hMNonneg12 (by linarith)
  have hScaledWeightedSumBound : 16560 * (M * (9 * (k * t * E) + 5 * t + extraTerm + 26 * tailTerm)) ≤
      10 ^ 8 * (M * (k * t * E / 2 + t / 2 + extraTerm + tailTerm)) := by
    have := mul_nonneg hMNonneg12 hKtENonneg
    have := mul_nonneg hMNonneg12 ht.le
    have := mul_nonneg hMNonneg12 hPowNonneg6
    have := mul_nonneg hMNonneg12 hScaledTermNonneg
    linarith
  have hThetaPowMulBound := mul_le_mul_of_nonneg_left hScaledWeightedSumBound (pow_nonneg hThetaNonneg11.le (scaleExponent3 + 3))
  have hRightMulBound := mul_le_mul_of_nonneg_right hThetaPowLe12 hMHalfSumNonneg
  have hScaledQLower := mul_le_mul_of_nonneg_left hMainBound9
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16560) hKtPos.le) (pow_nonneg hThetaNonneg11.le 3))
  have eA : 40 * (414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t) * (Y + w + 1) =
      16560 * (k * t) * Θ ^ 3 * (k * Real.sqrt M * (Y + w + 1)) := by ring
  have eB : 16560 * ((k : ℝ) * t) * Θ ^ 3 * (Θ ^ scaleExponent3 * (M * (9 * (k * t * E) + 5 * t + extraTerm + 26 * tailTerm))) =
      k * t * (Θ ^ (scaleExponent3 + 3) * (16560 * (M * (9 * (k * t * E) + 5 * t + extraTerm + 26 * tailTerm)))) := by ring
  have hKtMulEstimate := mul_le_mul_of_nonneg_left hThetaPowMulBound hKtPos.le
  have hKtPCubeBound := mul_le_mul_of_nonneg_left hRightMulBound hKtPos.le
  have hKtThetaProductEq : (k : ℝ) * t * (Θ ^ (scaleExponent3 + 3) * (10 ^ 8 * (M * (k * t * E / 2 + t / 2 + extraTerm + tailTerm)))) =
      k * t * (10 ^ 8 * Θ ^ (scaleExponent3 + 3) * (M * (k * t * E / 2 + t / 2 + extraTerm + tailTerm))) := by ring
  rw [hDivReassoc]
  linarith only [hTauEstimate, eA, hScaledQLower, eB, hKtMulEstimate, hKtThetaProductEq, hKtPCubeBound]

end ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2.SplitSlopeEstimates
