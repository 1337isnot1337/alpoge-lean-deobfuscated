/- Reading edition
States one large conjunction of real-parameter inequalities. The hypotheses are
polynomial growth bounds relating Theta, T, h and Lambda, with bounds on the auxiliary
parameters. The conclusions bound the defined error terms and scaled combinations.
Warning: `hSquareLower` carries two meanings, a nonnegativity fact and an inverse bound,
and `hLogThetaBound` states L at most Theta, with no logarithm. Plain names `hCaseZero`,
`hCardSigma2`, `hOneLePow7` and `hLogBoundDef` also state the wrong object.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.T.TowerSandwichParameterBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.DefectVanishesOn.ChartParameterBounds

set_option maxHeartbeats 800000 in
theorem scale_parameter_estimates (C₀ T h Θ Λ r M L R D o modulusParam basePoint ch : ℝ) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (hThetaPowLeT12 : Θ ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ T) (hTPowLeH3 : T ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ h)
    (hΛ : (h * T) ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ Λ) (hLogHTLe2 : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r)
    (hrM : r + 1 ≤ M) (hMLeTheta2 : M ≤ Θ) (hOneLeL4 : 1 ≤ L) (hLogThetaBound : L ≤ Θ)
    (hModulusLower : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ modulusParam)
    (hModulusUpper : modulusParam ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hD0 : 0 ≤ D) (hD1 : D ≤ h * T) (hR : 1 ≤ R) (hONonneg : 0 ≤ o)
    (hOBound4 : o ≤ T ^ (-(6 / 10 : ℝ))) (hBasePointNonneg : 0 ≤ basePoint) (hBasePointLe : basePoint ≤ R + o) (hChNonneg : 0 ≤ ch) (hChLe : ch ≤ (r + 1) ^ 2) :
    let S := (h * T) ^ 3
    let σ := Real.sqrt (M * L) + 1
    let baseError := (r + 1) ^ 2 * (R + T⁻¹)
    let logError := ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S
    let logBound := baseError + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2
    let extendedError := logError + (r + 2) * T ^ 6 * Real.log S
    let errorTerm := (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹
    let ν := Real.sqrt (r ^ 3) * basePoint
    let ϖ := 2 / 5 * h
    let tBound := 3 * (modulusParam / ϖ) + C₀ * (errorTerm + T⁻¹ + 1 / ϖ)
    let sBound := 10 * extendedError + C₀ * (ϖ * (ν + errorTerm + 1) ^ 2 + modulusParam * Real.log (6 * modulusParam) / ϖ + T ^ 6 * Real.log S)
    (0 < h ∧ 100 ≤ S ∧ 10 ^ 9 ≤ T ∧ T ≤ S ∧ T ^ 8 ≤ S ∧ 1 / T ≤ T⁻¹ ∧ T⁻¹ ≤ 1 ∧ S ^ 140 ≤ Λ) ∧
    ((r + 1) ^ 2 * (R + 1) ≤ T ∧ (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧
    (r ≤ T ∧ 1 ≤ σ ∧ σ ≤ T ∧ M * L ≤ σ ^ 2 ∧ logBound ≤ T ∧ extendedError ≤ S / 10 ^ 9) ∧
    (1 ≤ ϖ ∧ 0 ≤ logBound ∧ 0 ≤ errorTerm ∧ 0 ≤ extendedError ∧ ϖ * (4 * logBound + 4 * errorTerm + 2) + 4 ≤ modulusParam ∧
      modulusParam / ϖ + 4 * logBound + 4 * errorTerm + 10 ≤ T ∧
      C₀ * (10 * extendedError + ϖ * (ν + errorTerm + 1) ^ 2 + modulusParam * Real.log (6 * modulusParam) / ϖ + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧
    ((10 * r)⁻¹ ≤ T ∧ tBound ≤ T ∧ sBound ≤ S / 10 ^ 9) ∧
    ((10 * r)⁻¹ * tBound + T⁻¹ ≤ modulusParam / ϖ + 2 ∧
      (10 * r)⁻¹ * sBound + T ^ 6 * Real.log S ≤
        (10 * r)⁻¹ * (10 * ch * D + 1000 * C₀ * ϖ * r ^ 3 * (basePoint + 1) ^ 2) + T ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ∧
      (10 * r)⁻¹ * (C₀ * (errorTerm + T⁻¹ + 1 / ϖ)) + T⁻¹ ≤ 1000 * C₀ * r ^ 2 * o + T ^ (-(9 / 10 : ℝ))) ∧
    ((10 * r)⁻¹ * (C₀ * (ν + errorTerm + 1)) ≤ 1000 * C₀ * Real.sqrt r * (basePoint + 1) ∧
      M * L ≤ T ^ (1 / 1000 : ℝ) ∧ (10 * r)⁻¹ * (3 * (8 * r)) ≤ 100 ∧
      (10 * r)⁻¹ * (3 * (0 + 2 / ϖ)) ≤ 1000 * C₀ / T) := by
  obtain ⟨K, hKEq⟩ : ∃ K : ℕ, K = ⌈1000 * C₀⌉₊ + 1 := ⟨_, rfl⟩
  rw [← hKEq] at hThetaPowLeT12 hTPowLeH3 hΛ ⊢
  intro S σ baseError logError logBound extendedError errorTerm ν ϖ tBound sBound
  have hSd : S = (h * T) ^ 3 := rfl
  have hSigmaEq : σ = Real.sqrt (M * L) + 1 := rfl
  have hRBoundDef : baseError = (r + 1) ^ 2 * (R + T⁻¹) := rfl
  have hLogBoundDef : logError = ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S := rfl
  have hSigmaExpressionEq : logBound = baseError + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2 := rfl
  have hLogCorrectionEq : extendedError = logError + (r + 2) * T ^ 6 * Real.log S := rfl
  have hOffsetDef : errorTerm = (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ := rfl
  have hNuEq : ν = Real.sqrt (r ^ 3) * basePoint := rfl
  have hVarpiDef : ϖ = 2 / 5 * h := rfl
  have hTBoundDef : tBound = 3 * (modulusParam / ϖ) + C₀ * (errorTerm + T⁻¹ + 1 / ϖ) := rfl
  have hSBoundDef : sBound = 10 * extendedError + C₀ * (ϖ * (ν + errorTerm + 1) ^ 2 + modulusParam * Real.log (6 * modulusParam) / ϖ +
      T ^ 6 * Real.log S) := rfl
  clear_value S σ baseError logError logBound extendedError errorTerm ν ϖ tBound sBound
  obtain ⟨Q, u, X, Y, hA, hRLeQ, hRTwoLeQ, hSqLe, hLogLeQY, hLogNonneg, hRSqMulLeT, hSumLeS, hSumAux, hTermNonneg, hLeCubeQ, hLeTwoQCube, hLogBoundNonneg, hLeQFourth,
      hCaseZero, hLeQFourY, hLeS2, hOffsetNonneg, hOffsetLe2, hOffsetLeOne, hVarpiLe2, hLeT3, hNuNonneg2, hLeTwoQ, hNuLe5, hChartValueEq, hBoundC2, hAux6, hW,
      hWNeZero, hFinal3⟩ :=
    TowerSandwichBounds.normalized_model_identities C₀ T h Θ Λ r M L R modulusParam o S σ ϖ K D ch basePoint baseError logError logBound extendedError errorTerm ν hKEq hC₀ hT hΘ hThetaPowLeT12 hTPowLeH3 hΛ hLogHTLe2 hr hrM hMLeTheta2 hOneLeL4 hLogThetaBound hModulusLower hModulusUpper hR hOBound4 hSd hSigmaEq hVarpiDef hD0 hD1 hChNonneg hChLe hONonneg hBasePointNonneg hBasePointLe hRBoundDef hLogBoundDef
      hSigmaExpressionEq hLogCorrectionEq hOffsetDef hNuEq
  unfold ShiftGeneratorData.normalizedShiftParams at hA
  obtain ⟨hQAux, hud, hDStep, hYBound2, hK, hThetaOne, hTBound, hOneLeT, hr0, hCNonneg, hThetaSq, hSixBound, hQPos, hOneLeQ, hHundredThetaLeQ, hQp,
      hQPowMono, hQs, hQLeT2, hTTenLeH, hhNonneg2, hLower, hInvTNonneg, htLower, hVarpiNonneg3, hVarpiLeH, hTLeWeight, hOneLeVarpi, hFixedW, hInvVarpiLe, hVarpiMulRecip,
      hu0, hPairAux3, hu1, hTScale, hInvUPos, huu2, hInvULeOne, htu, hEvalNoneNeZero, hTNegNineTenths2, hQPowMulInvULeOne, hOneLeLogT2, hOneLeHT, hLogT, hLogS,
      hLogScaleNonneg, hLogSLeThreeQ, hMLNonneg, hMLLeThetaSq, hs0, hSqrtAux2, hs1, hSupport13, hσ1, hSigmaLeQ, hCardSigma2, hLamLowerBound, hLogSigmaNonneg2, hLogSigmaLeLogT, hLamNonneg,
      hLogRatioAddOneLeQ, hRadiusBound8, hSqAux5, hScaleAux19, hXVarpiLower, hAnalytic23, hCZeroLeQ, hBoundSign2, hLeQVarpi, hDivVarpiLeQ, hDivVarpiNonneg, hLogSixMulNonneg, hLogSixMulLe, hMulLogDivVarpiLe,
      hMulLogDivVarpiNonneg, hsrBound, hOneLeSqrtR, hSqrtRLeR, hCube, hOneLeRMulSqrt, hRMulSqrtLeQSq, hRMulSqrtSq, hTSixPos, hOneLePow7, hYNonneg, hHTLeY, hTSixLeY, hhUpper2,
      hYBound, hS, hGrowth3, hTS, hTEightLeS, hT9, hSPowLeLambda⟩ := hA
  have hInvTenRPos : 0 < (10 * r)⁻¹ := inv_pos.2 (by linarith)
  have hInvTenRMulREq : (10 * r)⁻¹ * r = 1 / 10 := by rw [mul_inv, inv_mul_cancel_right₀ hr0.ne']; norm_num
  have hInvTenRLeTenth : (10 * r)⁻¹ ≤ 1 / 10 := by
    linarith [mul_le_mul_of_nonneg_left hr hInvTenRPos.le]
  have hTBoundLe : tBound ≤ T := by
    rw [hTBoundDef]
    have a1 : C₀ * (errorTerm + T⁻¹ + 1 / ϖ) ≤ Q * 3 := mul_le_mul hCZeroLeQ (by linarith) (by linarith) hQPos.le
    have a2 : 6 * Q ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hQPos.le
    have a3 := hQp 2 (by norm_num)
    linarith
  have hSBoundLe : sBound ≤ S / 10 ^ 9 := by
    rw [hSBoundDef]
    have a1 : 10 * extendedError ≤ C₀ * (10 * extendedError) := le_mul_of_one_le_left (by linarith) hC₀
    linarith
  have hCorrectionLeOne : C₀ * (errorTerm + T⁻¹ + 1 / ϖ) ≤ 1 := by
    have a1 : errorTerm + T⁻¹ + 1 / ϖ ≤ 7 * Q ^ 2 * u⁻¹ := by
      have := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hOneLeQ) hInvUPos.le
      linarith
    have a2 : C₀ * (errorTerm + T⁻¹ + 1 / ϖ) ≤ Q * (7 * Q ^ 2 * u⁻¹) :=
      mul_le_mul hCZeroLeQ a1 (by linarith) hQPos.le
    have a3 : 7 * Q ^ 3 * u⁻¹ ≤ Q ^ 4 * u⁻¹ :=
      mul_le_mul_of_nonneg_right (hQs 3 7 (by norm_num)) hInvUPos.le
    have hSquareLower := hQPowMulInvULeOne 4 (by norm_num)
    linarith
  have hScaledTBound : (10 * r)⁻¹ * tBound + T⁻¹ ≤ modulusParam / ϖ + 2 := by
    rw [hTBoundDef]
    have a1 : (10 * r)⁻¹ * (3 * (modulusParam / ϖ)) ≤ 1 * (modulusParam / ϖ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hDivVarpiNonneg
    have a2 : (10 * r)⁻¹ * (C₀ * (errorTerm + T⁻¹ + 1 / ϖ)) ≤ (10 * r)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hCorrectionLeOne hInvTenRPos.le
    linarith
  have hScaledSBound : (10 * r)⁻¹ * sBound + T ^ 6 * Real.log S ≤
      (10 * r)⁻¹ * (10 * ch * D + 1000 * C₀ * ϖ * r ^ 3 * (basePoint + 1) ^ 2) + T ^ (10000 * K) := by
    have hNuSumSqLe : (ν + errorTerm + 1) ^ 2 ≤ 1000 * r ^ 3 * (basePoint + 1) ^ 2 := by
      have a1 : ν + errorTerm + 1 ≤ 2 * (r * Real.sqrt r) * (basePoint + 1) := by
        rw [hNuEq, hCube]
        linarith [mul_le_mul_of_nonneg_right hOneLeRMulSqrt (by linarith : (0 : ℝ) ≤ basePoint + 1)]
      have a2 : (ν + errorTerm + 1) ^ 2 ≤ (2 * (r * Real.sqrt r) * (basePoint + 1)) ^ 2 :=
        pow_le_pow_left₀ hBoundC2 a1 2
      have a3 : (2 * (r * Real.sqrt r) * (basePoint + 1)) ^ 2 = 4 * r ^ 3 * (basePoint + 1) ^ 2 := by
        rw [show (2 * (r * Real.sqrt r) * (basePoint + 1)) ^ 2 = 4 * (r * Real.sqrt r) ^ 2 * (basePoint + 1) ^ 2 by ring,
          hRMulSqrtSq]
      have hSquareLower : 0 ≤ r ^ 3 * (basePoint + 1) ^ 2 := mul_nonneg (pow_pos hr0 3).le (sq_nonneg _)
      linarith
    have k1' : C₀ * (ϖ * (ν + errorTerm + 1) ^ 2) ≤ 1000 * C₀ * ϖ * r ^ 3 * (basePoint + 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hNuSumSqLe (mul_nonneg hCNonneg hVarpiNonneg3.le)
      linarith
    obtain ⟨V, hVEq⟩ : ∃ V : ℝ, V = 10 * (((r + 1) ^ 2 + (r + 2)) * (T ^ 6 * Real.log S)) +
        C₀ * (modulusParam * Real.log (6 * modulusParam) / ϖ + T ^ 6 * Real.log S) := ⟨_, rfl⟩
    have hVNonneg : 0 ≤ V := by
      rw [hVEq]
      have := mul_nonneg (add_nonneg (sq_nonneg (r + 1)) (by linarith : (0 : ℝ) ≤ r + 2)) hLogNonneg
      have := mul_nonneg hCNonneg (add_nonneg hMulLogDivVarpiNonneg hLogNonneg)
      linarith
    have hVAddLogTermLe : V + T ^ 6 * Real.log S ≤ T ^ (10000 * K) := by
      rw [hVEq]
      have hTSixthLogSLe : T ^ 6 * Real.log S ≤ 3 * Q * T ^ 6 := by
        linarith [mul_le_mul_of_nonneg_left hLogSLeThreeQ hTSixPos.le]
      have hRSumLeTwoQSq : (r + 1) ^ 2 + (r + 2) ≤ 2 * Q ^ 2 := by
        linarith [le_self_pow₀ hOneLeQ (by norm_num : 2 ≠ 0)]
      have hRSumMulLogTermLe : ((r + 1) ^ 2 + (r + 2)) * (T ^ 6 * Real.log S) ≤ (2 * Q ^ 2) * (3 * Q * T ^ 6) :=
        mul_le_mul hRSumLeTwoQSq hTSixthLogSLe hLogNonneg (by positivity)
      have hCScaledSumLe : C₀ * (modulusParam * Real.log (6 * modulusParam) / ϖ + T ^ 6 * Real.log S) ≤
          Q * (3 * Q ^ 2 + 3 * Q * T ^ 6) :=
        mul_le_mul hCZeroLeQ (by linarith) (add_nonneg hMulLogDivVarpiNonneg hLogNonneg) hQPos.le
      have hQCubeLeMulTSixth : Q ^ 3 ≤ Q ^ 3 * T ^ 6 := le_mul_of_one_le_right (pow_pos hQPos 3).le hOneLePow7
      have hQMulTSixthLeCube : Q * T ^ 6 ≤ Q ^ 3 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeQ (by norm_num)) hTSixPos.le
      have hQSqMulTSixthLeCube : Q ^ 2 * T ^ 6 ≤ Q ^ 3 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (hQPowMono 2 3 (by norm_num)) hTSixPos.le
      have hSeventyQCubeMulTSixthLe : 70 * Q ^ 3 * T ^ 6 ≤ Q ^ 4 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (hQs 3 70 (by norm_num)) hTSixPos.le
      have hQFourthMulTSixthLe : Q ^ 4 * T ^ 6 ≤ T * T ^ 6 := mul_le_mul_of_nonneg_right (hQp 4 (by norm_num)) hTSixPos.le
      have hQCubeMulTSixthNonneg : 0 ≤ Q ^ 3 * T ^ 6 := (mul_pos (pow_pos hQPos 3) hTSixPos).le
      have hTSeventhLePow : T * T ^ 6 ≤ T ^ (10000 * K) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hOneLeT (by omega)
      linarith
    have split : sBound = 10 * (ch * D) + V + C₀ * (ϖ * (ν + errorTerm + 1) ^ 2) := by
      rw [hSBoundDef, hLogCorrectionEq, hLogBoundDef, hVEq]; ring
    rw [split]
    have m1 := mul_le_mul_of_nonneg_left k1' hInvTenRPos.le
    have hInvTenRMulVLe : (10 * r)⁻¹ * V ≤ V := mul_le_of_le_one_left hVNonneg (by linarith)
    linarith
  have hScaledCorrection : (10 * r)⁻¹ * (C₀ * (errorTerm + T⁻¹ + 1 / ϖ)) + T⁻¹ ≤
      1000 * C₀ * r ^ 2 * o + T ^ (-(9 / 10 : ℝ)) := by
    rw [hTNegNineTenths2, hOffsetDef]
    have p1 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ r - 1)]
    have hInvMulSq : (10 * r)⁻¹ * r ^ 2 = r / 10 := by rw [sq, ← mul_assoc, hInvTenRMulREq]; ring
    have c1 : (10 * r)⁻¹ * (r + 1) ^ 2 ≤ 1000 * r ^ 2 := by
      have := mul_le_mul_of_nonneg_left p1 hInvTenRPos.le
      linarith
    have c2 := mul_le_mul_of_nonneg_right c1 (mul_nonneg hCNonneg hONonneg)
    obtain ⟨G, hGEq⟩ : ∃ G : ℝ, G = (r + 1) ^ 2 * T⁻¹ + (2 * r + r + 3) * T⁻¹ + T⁻¹ + 1 / ϖ :=
      ⟨_, rfl⟩
    have hGNonneg2 : 0 ≤ G := by
      rw [hGEq]
      have := mul_nonneg (sq_nonneg (r + 1)) hInvTNonneg.le
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * r + r + 3) hInvTNonneg.le
      linarith
    have hCMulGLe : C₀ * G ≤ Q * (2 * Q ^ 2 * T⁻¹) := by
      refine mul_le_mul hCZeroLeQ ?_ hGNonneg2 hQPos.le
      rw [hGEq]
      have d1 := mul_le_mul_of_nonneg_right hSqLe hInvTNonneg.le
      have d2 := mul_le_mul_of_nonneg_right (by linarith : 2 * r + r + 3 ≤ 3 * Q) hInvTNonneg.le
      have d3 : 3 * Q + 2 ≤ Q ^ 2 := by
        rw [sq]; linarith [mul_le_mul_of_nonneg_right (by linarith : (5 : ℝ) ≤ Q) hQPos.le]
      have hMulInvTLe := mul_le_mul_of_nonneg_right d3 hInvTNonneg.le
      linarith
    have hInvTenRMulCGLe : (10 * r)⁻¹ * (C₀ * G) ≤ C₀ * G :=
      mul_le_of_le_one_left (mul_nonneg hCNonneg hGNonneg2) (by linarith)
    have hCubeSumMulInvTLe : (2 * Q ^ 3 + 1) * T⁻¹ ≤ u * T⁻¹ := by
      refine mul_le_mul_of_nonneg_right ?_ hInvTNonneg.le
      have e1 : 3 * Q ^ 3 ≤ Q ^ 4 := hQs 3 3 (by norm_num)
      have e2 : Q ^ 4 ≤ Q ^ 1000 := hQPowMono 4 1000 (by norm_num)
      have hOneLeQCube : 1 ≤ Q ^ 3 := one_le_pow₀ hOneLeQ
      linarith
    have split : C₀ * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ + T⁻¹ + 1 / ϖ) =
        C₀ * (r + 1) ^ 2 * o + C₀ * G := by
      rw [hGEq]; ring
    rw [split]
    linarith
  have hScaledNuBound : (10 * r)⁻¹ * (C₀ * (ν + errorTerm + 1)) ≤ 1000 * C₀ * Real.sqrt r * (basePoint + 1) := by
    have hInvTenRMulNuEq : (10 * r)⁻¹ * ν = Real.sqrt r * basePoint / 10 := by
      rw [hNuEq, hCube]
      calc (10 * r)⁻¹ * (r * Real.sqrt r * basePoint) = ((10 * r)⁻¹ * r) * Real.sqrt r * basePoint := by ring
        _ = Real.sqrt r * basePoint / 10 := by rw [hInvTenRMulREq]; ring
    have a1 : (10 * r)⁻¹ * (errorTerm + 1) ≤ (10 * r)⁻¹ * 2 := mul_le_mul_of_nonneg_left (by linarith) hInvTenRPos.le
    have a2 : 0 ≤ Real.sqrt r * basePoint := mul_nonneg hsrBound hBasePointNonneg
    have a3 : (10 * r)⁻¹ * (ν + errorTerm + 1) ≤ 1000 * Real.sqrt r * (basePoint + 1) := by linarith
    have := mul_le_mul_of_nonneg_left a3 hCNonneg
    linarith
  have hMLBound : M * L ≤ T ^ (1 / 1000 : ℝ) := by
    have hw0 : 0 < T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos hTBound _
    have hw : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTBound.le]; norm_num
    have hQTenthLeTRpow : Q ^ 10 ≤ T ^ (1 / 1000 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) hw0.le ?_
      rw [hw, ← pow_mul]; exact hQp _ (by norm_num)
    have := le_self_pow₀ hOneLeQ (by norm_num : 10 ≠ 0)
    linarith
  have hScaledRBound : (10 * r)⁻¹ * (3 * (8 * r)) ≤ 100 := by linarith
  have hScaledInvVarpi : (10 * r)⁻¹ * (3 * (0 + 2 / ϖ)) ≤ 1000 * C₀ / T := by
    have a1 : 1000 * C₀ / T = 1000 * C₀ * T⁻¹ := div_eq_mul_inv _ _
    have a2 : (2 : ℝ) / ϖ = 2 * (1 / ϖ) := by ring
    have a3 : (10 * r)⁻¹ * (1 / ϖ) ≤ 1 / 10 * T⁻¹ := mul_le_mul hInvTenRLeTenth hInvVarpiLe hFixedW.le (by norm_num)
    have hSquareLower : T⁻¹ ≤ C₀ * T⁻¹ := le_mul_of_one_le_left hInvTNonneg.le hC₀
    rw [a1, a2]
    linarith
  refine ⟨⟨hhNonneg2, by linarith, hT9, hTS, hTEightLeS, (one_div T).le, htLower, hSPowLeLambda⟩, ⟨hRSqMulLeT, hSumLeS⟩,
    ⟨by linarith, hσ1, hCardSigma2, by rw [hSigmaEq]; linarith [hSqrtAux2, hs0], hLeQFourth.trans (hQp 4 (by norm_num)), hLeS2⟩,
    ⟨hOneLeVarpi, hLogBoundNonneg, hOffsetNonneg, hCaseZero, hVarpiLe2, hLeT3, hFinal3⟩, ⟨by linarith, hTBoundLe, hSBoundLe⟩, ⟨hScaledTBound, hScaledSBound, hScaledCorrection⟩,
    ⟨hScaledNuBound, hMLBound, hScaledRBound, hScaledInvVarpi⟩⟩

end ZetaTheory.DefectVanishesOn.ChartParameterBounds
