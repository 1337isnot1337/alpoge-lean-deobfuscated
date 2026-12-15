/- Reading edition
Extends the normalized parameter package with further bounds on auxiliary quantities,
ending in an estimate showing a combined logarithmic error term is at most S/10⁹.
-/

module

public import P.Zeta.N.NormalizedShiftParameterIdentities

@[expose] public section

noncomputable section

namespace ZetaTheory.DefectVanishesOn.ChartParameterBounds.TowerSandwichBounds

set_option maxHeartbeats 800000 in
theorem normalized_model_identities (C₀ T h Θ Λ r M L R modulus5 o S σ ϖ : ℝ) (K : ℕ) (D ch basePoint5 baseError3 logError2 logBound8 extendedError errorTerm10 ν : ℝ) (hKDef8 : K = ⌈1000 * C₀⌉₊ + 1) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (hThetaPowLeT12 : Θ ^ (10000 * K) ≤ T) (hTPowLeH3 : T ^ (10000 * K) ≤ h) (hΛ : (h * T) ^ (10000 * K) ≤ Λ)
    (hLogHTLe2 : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) (hMLeTheta2 : M ≤ Θ) (hOneLeL4 : 1 ≤ L) (hLogThetaBound : L ≤ Θ)
    (hEncodedGe : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ modulus5)
    (hEncodedLe2 : modulus5 ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hR : 1 ≤ R) (hOBound4 : o ≤ T ^ (-(6 / 10 : ℝ)))
    (hSd : S = (h * T) ^ 3) (hSigmaDef3 : σ = Real.sqrt (M * L) + 1) (hVarpiDef : ϖ = 2 / 5 * h)
    (hD0 : 0 ≤ D) (hD1 : D ≤ h * T) (hChNonneg : 0 ≤ ch) (hChLe : ch ≤ (r + 1) ^ 2) (hONonneg : 0 ≤ o) (hOriginNonneg : 0 ≤ basePoint5)
    (hOriginLe : basePoint5 ≤ R + o) (hRBoundDef : baseError3 = (r + 1) ^ 2 * (R + T⁻¹))
    (hLogBoundDef : logError2 = ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S)
    (hBudgetDef : logBound8 = baseError3 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2)
    (hDedekind : extendedError = logError2 + (r + 2) * T ^ 6 * Real.log S)
    (hOffsetDef : errorTerm10 = (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) (hNuDef3 : ν = Real.sqrt (r ^ 3) * basePoint5) :
    ∃ Q u X Y : ℝ, ShiftGeneratorData.normalizedShiftParams C₀ T h Θ Λ r M L R modulus5 o S σ ϖ K Q u X Y ∧
      (r + 1 ≤ Q) ∧ (r + 2 ≤ Q) ∧ ((r + 1) ^ 2 ≤ Q ^ 2) ∧ (T ^ 6 * Real.log S ≤ 3 * Q * Y) ∧
      (0 ≤ T ^ 6 * Real.log S) ∧ ((r + 1) ^ 2 * (R + 1) ≤ T) ∧
      ((r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧ (0 ≤ baseError3) ∧
      (0 ≤ 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹))) ∧
      (20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ 20 * Q ^ 3) ∧ (baseError3 ≤ 2 * Q ^ 3) ∧ (0 ≤ logBound8) ∧
      (logBound8 ≤ Q ^ 4) ∧ (0 ≤ extendedError) ∧ (extendedError ≤ Q ^ 4 * Y) ∧ (extendedError ≤ S / 10 ^ 9) ∧ (0 ≤ errorTerm10) ∧
      (errorTerm10 ≤ 5 * Q ^ 2 * u⁻¹) ∧ (errorTerm10 ≤ 1) ∧ (ϖ * (4 * logBound8 + 4 * errorTerm10 + 2) + 4 ≤ modulus5) ∧
      (modulus5 / ϖ + 4 * logBound8 + 4 * errorTerm10 + 10 ≤ T) ∧ (0 ≤ ν) ∧ (basePoint5 ≤ 2 * Q) ∧ (ν ≤ 2 * Q ^ 3) ∧
      (ν + errorTerm10 + 1 ≤ 3 * Q ^ 3) ∧ (0 ≤ ν + errorTerm10 + 1) ∧ (ϖ * (ν + errorTerm10 + 1) ^ 2 ≤ 9 * Q ^ 6 * Y) ∧
      (10 * extendedError + ϖ * (ν + errorTerm10 + 1) ^ 2 + modulus5 * Real.log (6 * modulus5) / ϖ + T ^ 6 * Real.log S ≤ Q ^ 7 * Y) ∧
      (0 ≤ 10 * extendedError + ϖ * (ν + errorTerm10 + 1) ^ 2 + modulus5 * Real.log (6 * modulus5) / ϖ + T ^ 6 * Real.log S) ∧
      (C₀ * (10 * extendedError + ϖ * (ν + errorTerm10 + 1) ^ 2 + modulus5 * Real.log (6 * modulus5) / ϖ + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) := by
  obtain ⟨Q, u, X, Y, hA⟩ := ShiftGeneratorData.normalized_model_identities C₀ T h Θ Λ r M L R modulus5 o S σ ϖ K hKDef8 hC₀ hT hΘ hThetaPowLeT12 hTPowLeH3 hΛ hLogHTLe2 hr hrM hMLeTheta2 hOneLeL4 hLogThetaBound hEncodedGe hEncodedLe2 hR hOBound4 hSd hSigmaDef3 hVarpiDef
  refine ⟨Q, u, X, Y, hA, ?_⟩
  unfold ShiftGeneratorData.normalizedShiftParams at hA
  obtain ⟨hQAux, hud, hDStep, hYBound2, hK, hThetaOne, hTBound, hOneLeT, hr0, hCNonneg, hThetaSq, hSixBound, hQPos, hOneLeQ, hHundredThetaLeQ, hQp,
      hQPowMono, hQs, hQLeT2, hTTenLeH, hhNonneg2, hLower, hScalarCondition, htLower, hVarpiNonneg3, hVarpiLeH, hTLeWeight, hOneLeVarpi, hFixedW, hInvVarpiLe, hVarpiMulRecip,
      hu0, hPairAux3, hu1, hTScale, hInvUPos, huu2, hInvULeOne, htu, hEvalNoneNeZero, hTNegNineTenths2, hQPowMulInvULeOne, hOneLeLogT2, hOneLeHT, hLogT, hLogS,
      hLogScaleNonneg, hLogSLeThreeQ, hMLNonneg, hMLLeThetaSq, hs0, hSqrtAux2, hs1, hSupport13, hσ1, hSigmaLeQ, hCardSigma2, hLamLowerBound, hLogSigmaNonneg2, hLogSigmaLeLogT, hLamNonneg,
      hLogRatioAddOneLeQ, hRadiusBound8, hSqAux5, hScaleAux19, hXVarpiLower, hAnalytic23, hCZeroLeQ, hBoundSign2, hLeQVarpi, hDivVarpiLeQ, hDivVarpiNonneg, hLogSixMulNonneg, hLogSixMulLe, hMulLogDivVarpiLe,
      hMulLogDivVarpiNonneg, hsrBound, hOneLeSqrtR, hSqrtRLeR, hCube, hOneLeRMulSqrt, hRMulSqrtLeQSq, hRMulSqrtSq, hTSixPos, hOneLePow7, hYNonneg, hHTLeY, hTSixLeY, hhUpper2,
      hYBound, hS, hGrowth3, hTS, hTEightLeS, hT9, hSPowLeLambda⟩ := hA
  have hR1LeQ : r + 1 ≤ Q := by linarith
  have hR2LeQ : r + 2 ≤ Q := by linarith
  have hR1SqLeQSq : (r + 1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) hR1LeQ 2
  have hLogTermLe : T ^ 6 * Real.log S ≤ 3 * Q * Y := by
    linarith [mul_le_mul_of_nonneg_left hLogSLeThreeQ hTSixPos.le,
      mul_le_mul_of_nonneg_left hTSixLeY (by linarith : (0 : ℝ) ≤ 3 * Q)]
  have hLogTermNonneg : 0 ≤ T ^ 6 * Real.log S := mul_nonneg hTSixPos.le hLogScaleNonneg
  have hRSqRLeT : (r + 1) ^ 2 * (R + 1) ≤ T := by
    calc (r + 1) ^ 2 * (R + 1) ≤ Q ^ 2 * (2 * Q) :=
          mul_le_mul hR1SqLeQSq (by linarith) (by linarith) (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
      _ ≤ Q ^ 4 := hQs 3 2 (by norm_num)
      _ ≤ T := hQp 4 (by norm_num)
  have hRSqSumLe : (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
    have e1 : D + T ^ 6 * Real.log S ≤ 4 * Q * Y := by
      linarith [mul_le_mul_of_nonneg_right hOneLeQ hYNonneg]
    calc (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ Q ^ 2 * (4 * Q * Y) :=
          mul_le_mul hR1SqLeQSq e1 (add_nonneg hD0 hLogTermNonneg) (sq_nonneg Q)
      _ = 4 * Q ^ 3 * Y := by ring
      _ ≤ Q ^ 11 * Y :=
          mul_le_mul_of_nonneg_right ((hQs 3 4 (by norm_num)).trans (hQPowMono 4 11 (by norm_num))) hYNonneg
      _ ≤ S / 10 ^ 9 := hGrowth3
  have hSectionsNonneg : 0 ≤ baseError3 := by rw [hRBoundDef]; exact mul_nonneg (sq_nonneg _) (by linarith)
  have hSigmaTermNonneg : 0 ≤ 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hSigmaTermLe : 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ 20 * Q ^ 3 := by
    have a1 : (r + 1) * σ ≤ Q * Q := mul_le_mul hR1LeQ hSigmaLeQ (by linarith) hQPos.le
    have a2 : (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ Q * Q * Q :=
      mul_le_mul a1 hLogRatioAddOneLeQ (by linarith) (mul_pos hQPos hQPos).le
    linarith
  have hSectionsLe : baseError3 ≤ 2 * Q ^ 3 := by
    rw [hRBoundDef]
    calc (r + 1) ^ 2 * (R + T⁻¹) ≤ Q ^ 2 * (2 * Q) :=
          mul_le_mul hR1SqLeQSq (by linarith) (by linarith) (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
  have hReducedNonneg : 0 ≤ logBound8 := by rw [hBudgetDef]; linarith
  have hReducedLe : logBound8 ≤ Q ^ 4 := by
    rw [hBudgetDef]
    have hQCubeLeQ4 : 23 * Q ^ 3 ≤ Q ^ 4 := hQs 3 23 (by norm_num)
    have hQLeQCube : Q ≤ Q ^ 3 := le_self_pow₀ hOneLeQ (by norm_num)
    linarith
  have hAuxNonneg : 0 ≤ extendedError := by
    rw [hDedekind, hLogBoundDef]
    have := mul_nonneg hChNonneg hD0
    have := mul_nonneg (sq_nonneg (r + 1)) hLogTermNonneg
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ r + 2) hLogTermNonneg
    linarith
  have hLeQFourY : extendedError ≤ Q ^ 4 * Y := by
    rw [hDedekind, hLogBoundDef]
    have d1 : ch * D ≤ Q ^ 2 * Y := mul_le_mul (hChLe.trans hR1SqLeQSq) (hD1.trans hHTLeY) hD0 (sq_nonneg Q)
    have d2 : (r + 1) ^ 2 * (T ^ 6 * Real.log S) ≤ Q ^ 2 * (3 * Q * Y) :=
      mul_le_mul hR1SqLeQSq hLogTermLe hLogTermNonneg (sq_nonneg Q)
    have d3 : (r + 2) * (T ^ 6 * Real.log S) ≤ Q * (3 * Q * Y) := mul_le_mul hR2LeQ hLogTermLe hLogTermNonneg hQPos.le
    have hQ2YLe : Q ^ 2 * Y ≤ Q ^ 3 * Y := mul_le_mul_of_nonneg_right (hQPowMono 2 3 (by norm_num)) hYNonneg
    have hQ3YLe : 7 * Q ^ 3 * Y ≤ Q ^ 4 * Y := mul_le_mul_of_nonneg_right (hQs 3 7 (by norm_num)) hYNonneg
    linarith
  have hLeS2 : extendedError ≤ S / 10 ^ 9 :=
    calc extendedError ≤ Q ^ 4 * Y := hLeQFourY
      _ ≤ Q ^ 11 * Y := mul_le_mul_of_nonneg_right (hQPowMono 4 11 (by norm_num)) hYNonneg
      _ ≤ S / 10 ^ 9 := hGrowth3
  have hOffsetNonneg : 0 ≤ errorTerm10 := by
    rw [hOffsetDef]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (mul_nonneg (by linarith) hScalarCondition.le)
  have hOffsetLe2 : errorTerm10 ≤ 5 * Q ^ 2 * u⁻¹ := by
    rw [hOffsetDef]
    have hRSqSumLeQ : (r + 1) ^ 2 * (o + T⁻¹) ≤ Q ^ 2 * (2 * u⁻¹) :=
      mul_le_mul hR1SqLeQSq (by linarith) (by linarith) (sq_nonneg Q)
    have hLinearLe : (2 * r + r + 3) * T⁻¹ ≤ (3 * Q) * u⁻¹ := mul_le_mul (by linarith) htu hScalarCondition.le (by linarith)
    have hQuLe : Q * u⁻¹ ≤ Q ^ 2 * u⁻¹ := mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeQ (by norm_num)) hInvUPos.le
    linarith
  have hOffsetLeOne : errorTerm10 ≤ 1 := by
    have := hQPowMulInvULeOne 3 (by norm_num)
    have h5 : 5 * Q ^ 2 * u⁻¹ ≤ Q ^ 3 * u⁻¹ := mul_le_mul_of_nonneg_right (hQs 2 5 (by norm_num)) hInvUPos.le
    linarith
  have hVarpiLe2 : ϖ * (4 * logBound8 + 4 * errorTerm10 + 2) + 4 ≤ modulus5 := by
    have p1 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ r - 1)]
    have p2 : baseError3 ≤ 4 * r ^ 2 * (R + 1) := by
      rw [hRBoundDef]; exact mul_le_mul p1 (by linarith) (by linarith) (by positivity)
    have hSigmaLe : (r + 1) * σ ≤ (2 * r) * (2 * Real.sqrt (M * L)) :=
      mul_le_mul (by linarith) (by rw [hSigmaDef3]; linarith) (by linarith) (by linarith)
    have hSigmaLogLe : (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤
        (2 * r) * (2 * Real.sqrt (M * L)) * (3 * Real.log T) :=
      mul_le_mul hSigmaLe (by rw [hLamLowerBound]; linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))
    have hRLeRSq : r * (Real.sqrt (M * L) * Real.log T) ≤ r ^ 2 * (Real.sqrt (M * L) * Real.log T) :=
      mul_le_mul_of_nonneg_right hSqAux5 hScaleAux19
    have hRSqLeRSqR : r ^ 2 ≤ r ^ 2 * R := le_mul_of_one_le_right (by positivity) hR
    have hThousandLe : 1000 * (r ^ 2 * (R + Real.sqrt (M * L) * Real.log T)) ≤ X := by
      rw [hDStep]
      linarith [mul_le_mul_of_nonneg_right hC₀ (mul_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2)
        (by linarith : (0 : ℝ) ≤ R + Real.sqrt (M * L) * Real.log T))]
    have hRSqLogNonneg : 0 ≤ r ^ 2 * (Real.sqrt (M * L) * Real.log T) := mul_nonneg (sq_nonneg r) hScaleAux19
    have q : 4 * logBound8 + 4 * errorTerm10 + 2 + 4 * (1 / ϖ) ≤ X := by
      rw [hBudgetDef]; linarith
    have := mul_le_mul_of_nonneg_left q hVarpiNonneg3.le
    linarith
  have hLeT3 : modulus5 / ϖ + 4 * logBound8 + 4 * errorTerm10 + 10 ≤ T := by
    have a1 : Q ≤ Q ^ 4 := le_self_pow₀ hOneLeQ (by norm_num)
    have a2 : 6 * Q ^ 4 ≤ Q ^ 5 := hQs 4 6 (by norm_num)
    have a3 := hQp 5 (by norm_num)
    linarith
  have hNuNonneg2 : 0 ≤ ν := by rw [hNuDef3]; exact mul_nonneg (Real.sqrt_nonneg _) hOriginNonneg
  have hLeTwoQ : basePoint5 ≤ 2 * Q := by linarith
  have hNuLe : ν ≤ 2 * Q ^ 3 := by
    rw [hNuDef3, hCube]
    calc r * Real.sqrt r * basePoint5 ≤ Q ^ 2 * (2 * Q) := mul_le_mul hRMulSqrtLeQSq hLeTwoQ hOriginNonneg (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
  have hNuSumLe : ν + errorTerm10 + 1 ≤ 3 * Q ^ 3 := by
    have := le_self_pow₀ hOneLeQ (by norm_num : 3 ≠ 0); linarith
  have hNuSumNonneg : 0 ≤ ν + errorTerm10 + 1 := by linarith
  have hVarpiSqLe : ϖ * (ν + errorTerm10 + 1) ^ 2 ≤ 9 * Q ^ 6 * Y := by
    have a1 : (ν + errorTerm10 + 1) ^ 2 ≤ (3 * Q ^ 3) ^ 2 := pow_le_pow_left₀ hNuSumNonneg hNuSumLe 2
    have a2 : ϖ * (ν + errorTerm10 + 1) ^ 2 ≤ Y * (3 * Q ^ 3) ^ 2 :=
      mul_le_mul (hVarpiLeH.trans hhUpper2) a1 (sq_nonneg _) hYNonneg
    linarith
  have hW : 10 * extendedError + ϖ * (ν + errorTerm10 + 1) ^ 2 + modulus5 * Real.log (6 * modulus5) / ϖ + T ^ 6 * Real.log S ≤
      Q ^ 7 * Y := by
    have a1 : Q ^ 4 * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (hQPowMono 4 6 (by norm_num)) hYNonneg
    have a2 : Q ^ 2 * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (hQPowMono 2 6 (by norm_num)) hYNonneg
    have a3 : Q * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeQ (by norm_num)) hYNonneg
    have hQ6YLe : 25 * Q ^ 6 * Y ≤ Q ^ 7 * Y := mul_le_mul_of_nonneg_right (hQs 6 25 (by norm_num)) hYNonneg
    have hQSqLeQSqY : Q ^ 2 ≤ Q ^ 2 * Y := le_mul_of_one_le_right (sq_nonneg Q) hYBound
    linarith
  have hTotalNonneg : 0 ≤ 10 * extendedError + ϖ * (ν + errorTerm10 + 1) ^ 2 + modulus5 * Real.log (6 * modulus5) / ϖ + T ^ 6 * Real.log S := by
    have := mul_nonneg hVarpiNonneg3.le (sq_nonneg (ν + errorTerm10 + 1)); linarith
  have hFinal3 : C₀ * (10 * extendedError + ϖ * (ν + errorTerm10 + 1) ^ 2 + modulus5 * Real.log (6 * modulus5) / ϖ +
      T ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
    calc _ ≤ Q * (Q ^ 7 * Y) := mul_le_mul hCZeroLeQ hW hTotalNonneg hQPos.le
      _ = Q ^ 8 * Y := by ring
      _ ≤ Q ^ 11 * Y := mul_le_mul_of_nonneg_right (hQPowMono 8 11 (by norm_num)) hYNonneg
      _ ≤ S / 10 ^ 9 := hGrowth3
  exact ⟨hR1LeQ, hR2LeQ, hR1SqLeQSq, hLogTermLe, hLogTermNonneg, hRSqRLeT, hRSqSumLe, hSectionsNonneg, hSigmaTermNonneg, hSigmaTermLe, hSectionsLe, hReducedNonneg, hReducedLe,
    hAuxNonneg, hLeQFourY, hLeS2, hOffsetNonneg, hOffsetLe2, hOffsetLeOne, hVarpiLe2, hLeT3, hNuNonneg2, hLeTwoQ, hNuLe, hNuSumLe, hNuSumNonneg, hVarpiSqLe, hW,
    hTotalNonneg, hFinal3⟩

end ZetaTheory.DefectVanishesOn.ChartParameterBounds.TowerSandwichBounds
