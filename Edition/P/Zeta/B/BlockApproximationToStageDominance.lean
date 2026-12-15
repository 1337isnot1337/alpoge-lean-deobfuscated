/- Reading edition
Combines block approximation data, band approximants, and smallness conditions on dyadic
rounding errors to establish stage dominance at β = 1/20.
-/

module
public import P.Zeta.B.BlockDataToWideProfileExpansion
public import P.Zeta.S.SelectedDyadicLayerReindexing
public import P.Zeta.S.ShiftedWeightStageConstruction
public import P.Zeta.S.SelectedThresholdProfileConcentration
public import P.Zeta.W.WeightConditionRefinement
public import P.Zeta.D.DyadicLayerWeightAndEnergyBounds
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.S.SplitProfileApproximationData
public import P.Zeta.G.GoodModuliForGridIntervals
public import P.Zeta.B.BinaryLayerDominanceTransfer
public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.W.WideProfileSupportAndWeightIdentities
public import P.Zeta.S.ShiftedWeightEnergyEstimates
public import P.Zeta.P.PlateauScaleSeparationBounds
public import P.Zeta.P.PlateauReplicatedHeightBound
public import P.Zeta.P.PlateauSquareRootCostBound
public import P.Zeta.P.PlateauErrorAndSizeEstimates
public import P.Zeta.P.PlateauIndexCardinalityComparison

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.SieveParams.IntegralDifferentialLift ZetaTheory.SieveParams.Sieve

open Classical

set_option maxHeartbeats 800000 in
theorem stageDominates_of_block_approximation (hH : BandApproximantExists) : ∃ (threshold3 C₀ : ℕ) (K : ℝ), 1 ≤ K ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ,
    ∀ {B x bound12 Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {h₀ N G eq eq₁ e'' : ℕ}
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {stepFamily : Φ × Fin (sc.n + 1) → WeightSystem} {k₀ : ℤ}
    {D R o ν U δ δ₁ baseHeight deltaScaled : ℝ},
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) →
    ParameterSet h η (1 / 20) sc.n k₀ → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ bound12 →
    DefectVanishesOn.BlockApproximationData w sc h η (1 / 20) sc.n Φ (2 ^ eq) (2 ^ eq₁) stepFamily k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))) →
    sc.T ^ (1 / 1000 : ℝ) / 16 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ baseHeight → D ≤ h * Fintype.card (Φ × Fin (sc.n + 1)) * baseHeight →
    0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) →
    0 ≤ ν → 0 ≤ deltaScaled → ν ^ 2 ≤ Fintype.card (Φ × Fin (sc.n + 1)) * deltaScaled → deltaScaled ≤ Θ →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    (eq : ℝ) * Real.log 2 ≤ bound12 → eq₁ ≤ eq → sc.n ≤ eq →
    e'' + 3 * segmentDegree (1 / 20) sc.n + 6 * sc.n ≤ eq₁ →
    sc.n * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e'' * Real.log 2 →
    6 * sc.n + (G + 1) * sc.n + 2 * sc.n ≤ e'' →
    10 ^ 5 * (eq : ℝ) * Real.log sc.T ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    Θ ^ 1000 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (10 : ℝ) ^ 5 ≤ 2 ^ h₀ → (2 : ℝ) ^ h₀ ≤ bound12 → 100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    K * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)) ≤ 1 →
    K * 2 ^ h₀ * (δ + Real.sqrt η) ≤ 1 →
    stageDominates w sc h η sc.n (Λ := Fin N × TaggedSmallIndex Φ (1 / 20) sc.n h₀) (fun α => taggedThresholdCount η (1 / 20) sc.n h₀ α.2)
      (fun s => 6 * sc.n + (G + 1) * s) (K * (baseHeight + sc.n * deltaScaled + sc.n)) sc.n
      (Real.sqrt N * Θ ^ 200 * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (K * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)))
      (3 * sc.n * Real.log sc.Y) (U - Θ ^ 500) (K * 2 ^ h₀ * (δ + Real.sqrt η)) := by
  obtain ⟨ceOne, C₁, C, hOneLe, hGlobal⟩ := exists_wide_expansion_of_block_data hH
  obtain ⟨ceTwo, C₂, hSl⟩ := transfer_dominance_to_binary_layers hH
  obtain ⟨cConst, hSpec⟩ := selected_layer_expansion_transfer
  obtain ⟨cf, hSizeP⟩ := exists_stage_of_shifted_expansion
  obtain ⟨ceThree, C₃, hSup⟩ := exists_good_modulus_general_window hH
  obtain ⟨ceFour, C₄, hC4Spec⟩ := exists_good_modulus_top_window hH
  obtain ⟨ceFactor, hFactorAux⟩ := admissibleDefect_scale_consequences (cConst + cf + 10 ^ 6)
  refine ⟨ceOne + ceTwo + ceThree + ceFour + ceFactor, C₁ + C₂ + C₃ + C₄ + (cConst + cf + 10 ^ 6), 10 ^ 12 * (C + 1),
    by linarith only [hOneLe], ?_⟩
  intro ce hce
  obtain ⟨c₁, hE⟩ := hGlobal ce (by omega)
  obtain ⟨c₂, hS⟩ := hSl ce (by omega)
  obtain ⟨c₃, hU⟩ := hSup ce (by omega)
  obtain ⟨c₄, hW⟩ := hC4Spec ce (by omega)
  obtain ⟨cFactor, hF⟩ := hFactorAux ce (by omega)
  refine ⟨c₁ + c₂ * 40 + c₃ + c₄ + cFactor + cConst + cf + (⌈C⌉₊ + 1) * 10 ^ 7, ?_⟩
  intro B x bound12 Θ w sc h η h₀ N G eq eq₁ e'' Φ _ _ _ stepFamily k₀ D R o ν U δ δ₁ baseHeight deltaScaled hx hSt hN hk₀ hX hHyp
    hUnitNondegenerate hUUpper3 hSizePos2 hRLeTheta hD0 hD6 hNonneg14 hErrBound10 hONonneg hoLeInvSqrt hNuNonneg3 hDeltaScaledNonneg hNuSqLe2 hDistAux2 hDeltaLower3 hδ1 hDeltaOneNonneg hDeltaLeOne2 hEqLog hExpBound5 hneq he''
    hLogSumLe7 hG hnn hN1 hN2 hHLe2 hhUpper hNotMaxIdeal hKReal hPairwise
  obtain ⟨hScaleOk, he, hTLeHT, hHTLeLo, hLoLeY, -, hBalance, -, hThetaLeT, hTLeH⟩ :=
    hF hx (hSt.mono hx (by omega) (by omega) le_rfl)
  have hTenPowLeT : (10 : ℝ) ^ 5000 ≤ sc.T := hScaleOk.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTenPowLeT
  have hTGeOne : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTenPowLeT
  have hTBound2 := PlateauNumericalBounds.thousand_le_log_of_large hTenPowLeT
  have hΘ : (100 : ℝ) ≤ Θ := hSt.step.ge
  have hOneLeTheta2 : (1 : ℝ) ≤ Θ := by linarith only [hΘ]
  have hScaleLeTheta : bound12 ≤ Θ := hSt.hScaleBoundLeTheta
  have hThetaSixLe : Θ ^ (10 ^ 6 : ℕ) ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) :=
    (pow_le_pow_right₀ hOneLeTheta2 (by omega)).trans hThetaLeT
  have hps := PlateauNumericalBounds.theta_pow_thousand_mul_le_small_pow hΘ hThetaSixLe
  have hThetaTBound := PlateauNumericalBounds.theta_pow_two_thousand_mul_le_rpow hTenPowLeT hΘ hThetaSixLe
  have hThetaPowLeT : ∀ k ≤ 2000, Θ ^ k * 10 ^ 200 ≤ sc.T ^ (1 / 1000 : ℝ) := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeTheta2 hk) (by positivity)) hThetaTBound
  have hTRootNonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos.le _
  have htT : sc.T ^ (1 / 1000 : ℝ) * 10 ^ 100 ≤ sc.T := by
    have h1 := PlateauNumericalBounds.small_rpow_le_rpow hTenPowLeT (a := 999 / 1000) (by norm_num)
    have e : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
      rw [← Real.rpow_add hTPos]; norm_num
    have : (10 : ℝ) ^ 100 ≤ sc.T ^ (999 / 1000 : ℝ) := by
      linarith only [h1, hps, mul_le_mul_of_nonneg_right (one_le_pow₀ hOneLeTheta2 : (1 : ℝ) ≤ Θ ^ 1000) (by norm_num : (0 : ℝ) ≤ 10 ^ 100)]
    calc _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by gcongr
      _ = sc.T := e.symm
  have hTPowLeH : sc.T ^ (10 ^ 6 : ℕ) ≤ h := (pow_le_pow_right₀ hTGeOne (by omega)).trans hTLeH
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hTGeOne).trans hTPowLeH
  have hHPos : 0 < h := by linarith only [hOneLeH]
  have hLogTLeLogHT : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hTPos (le_mul_of_one_le_left hTPos.le hOneLeH)
  have hLogTLeScale : Real.log sc.T ≤ bound12 := hLogTLeLogHT.trans hSt.hT
  have hLogTLeLogY : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log hTPos (by linarith only [hTLeHT, hHTLeLo, hLoLeY])
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hSt.step.hNBound5
  have hNLeScale : (sc.n : ℝ) ≤ bound12 := PlateauNumericalBounds.le_of_mul_le_of_one_le_right (by linarith only [hTBound2, hLogTLeLogY]) (by positivity) hSt.hSymm
  have hStepBound := PlateauNumericalBounds.le_of_mul_le_of_one_le_right (by linarith only [hTBound2, hLogTLeLogHT]) (by positivity) hSt.hLogHTLeN
  push_cast at hStepBound
  have hCScaledLeN : C * 10 ^ 7 ≤ sc.n := by
    linarith only [hStepBound, Nat.le_ceil C, Nat.cast_nonneg (α := ℝ) c₁, Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) c₃,
      Nat.cast_nonneg (α := ℝ) c₄, Nat.cast_nonneg (α := ℝ) cFactor, Nat.cast_nonneg (α := ℝ) cConst,
      Nat.cast_nonneg (α := ℝ) cf]
  have hSumLeN : (cConst : ℝ) + cf ≤ sc.n := by
    linarith only [hStepBound, Nat.cast_nonneg (α := ℝ) ⌈C⌉₊, Nat.cast_nonneg (α := ℝ) c₁, Nat.cast_nonneg (α := ℝ) c₂,
      Nat.cast_nonneg (α := ℝ) c₃, Nat.cast_nonneg (α := ℝ) c₄, Nat.cast_nonneg (α := ℝ) cFactor]
  have hM : (Fintype.card (Φ × Fin (sc.n + 1)) : ℝ) ≤ Θ := hSt.step.names
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (sc.n + 1)) := by exact_mod_cast Fintype.card_pos
  have hη := hSt.etaPos
  have hEtaSmall : η ≤ 1 / 10000 := hSt.step.scaleEta_pos_le_one
  have hInvEtaLeTheta : η⁻¹ ≤ Θ := hSt.step.eta
  have hP : (2 : ℝ) ^ h₀ ≤ Θ := hhUpper.trans hScaleLeTheta
  have hP1 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  have hPhiBound := PlateauNumericalBounds.card_wide_parameters_one_twentieth Φ sc.n
  have hLogTwoLower := Real.log_two_gt_d9
  have hLogTwoLt := Real.log_two_lt_d9
  have hEqLogLeTheta : (eq : ℝ) * Real.log 2 ≤ Θ := hEqLog.trans hScaleLeTheta
  have hK0 : (10 : ℝ) ^ 12 ≤ 10 ^ 12 * (C + 1) := by linarith only [hOneLe]
  have hSqrtErrNonneg := Real.sqrt_nonneg (sc.n * (δ + δ₁ + Real.sqrt η))
  have hsr := Real.sqrt_nonneg (sc.n / 2 ^ h₀)
  obtain ⟨hKs, hKr⟩ := PlateauNumericalBounds.small_summands_of_scaled_sum_le_one hK0 (mul_nonneg (by positivity) hSqrtErrNonneg) hsr hKReal
  have hSqrtEtaNonneg := Real.sqrt_nonneg η
  have hErrScaledLeOne : 2 ^ h₀ * (δ + Real.sqrt η) * 10 ^ 12 ≤ 1 :=
    (PlateauNumericalBounds.small_summands_of_scaled_sum_le_one hK0 (mul_nonneg (by positivity) (add_nonneg hDeltaLower3 hSqrtEtaNonneg)) le_rfl
      (by rw [add_zero, ← mul_assoc]; exact hPairwise)).1
  have hO1Nonneg : 0 ≤ o₁ sc := Real.rpow_nonneg hTPos.le _
  have hScaledErrorLeOne : o₁ sc * (Θ * 10 ^ 10) ≤ 1 := PlateauNumericalBounds.third_pow_decay_mul_theta_le_one hTenPowLeT hΘ hThetaSixLe
  have hThetaNonneg3 : (0 : ℝ) ≤ Θ := by linarith only [hΘ]
  have hThetaScaledLeT : Θ * 10 ^ 200 ≤ sc.T ^ (1 / 1000 : ℝ) := by simpa using hThetaPowLeT 1 (by norm_num)
  have hNNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hnLeTheta : (sc.n : ℝ) ≤ Θ := hNLeScale.trans hScaleLeTheta
  have hThousandNLeTheta : (sc.n : ℝ) * 1000 ≤ Θ := by
    linarith only [mul_le_mul_of_nonneg_left (hTBound2.trans hLogTLeLogY) hNNonneg, hSt.hSymm, hScaleLeTheta]
  have hTenSevenLeTheta : (10 : ℝ) ^ 7 ≤ Θ := by linarith only [hCScaledLeN, hOneLe, hnLeTheta]
  have hTenLeT : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hTenPowLeT
  have hTLeTSq : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hTGeOne (by norm_num)
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hTGeOne
  have hLogTLeTheta : Real.log sc.T ≤ Θ := hLogTLeScale.trans hScaleLeTheta
  have hEtaLeOne : η ≤ 1 := by linarith only [hEtaSmall]
  have hEtaLeSqrt := PlateauNumericalBounds.le_sqrt_of_mem_unit_interval hη.le hEtaLeOne
  have hXLower2 : 0 ≤ δ + δ₁ + Real.sqrt η := by linarith only [hDeltaLower3, hDeltaOneNonneg, hSqrtEtaNonneg]
  have hEtaLeSqrtErr : η ≤ Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) := by
    refine hEtaLeSqrt.trans (Real.sqrt_le_sqrt ?_)
    exact le_trans (hEtaLeSqrt.trans (by linarith only [hDeltaLower3, hDeltaOneNonneg])) (le_mul_of_one_le_left hXLower2 (by linarith only [hn2]))
  have hO1LeEta : o₁ sc ≤ η := PlateauNumericalBounds.small_error_le_eta hη hInvEtaLeTheta hO1Nonneg hScaledErrorLeOne
  have hOr : o₁ sc ≤ Real.sqrt (sc.n / 2 ^ h₀) :=
    PlateauNumericalBounds.small_error_le_sqrt_div hOneLeTheta2 (by linarith only [hn2]) (by positivity) hP hO1Nonneg hScaledErrorLeOne
  have hO1LeOne : o₁ sc ≤ 1 := by linarith only [hO1LeEta, hEtaLeOne]
  have hLogTSqLeN : 10 ^ 5 * Real.log sc.T ^ 2 ≤ sc.n := by
    have hq : (sc.n : ℝ) ≤ eq := by exact_mod_cast hneq
    have e1 : (sc.n : ℝ) * (10 ^ 5 * Real.log sc.T ^ 2) ≤ sc.n * sc.n := by
      calc (sc.n : ℝ) * (10 ^ 5 * Real.log sc.T ^ 2) ≤ eq * (10 ^ 5 * Real.log sc.T ^ 2) :=
            mul_le_mul_of_nonneg_right hq (by positivity)
        _ = 10 ^ 5 * eq * Real.log sc.T ^ 2 := by ring
        _ ≤ sc.n ^ 2 := hnn
        _ = sc.n * sc.n := by ring
    exact le_of_mul_le_mul_left e1 (by linarith only [hn2])
  obtain ⟨hLamBound, hNondegL, hLen⟩ := PlateauNumericalBounds.plateau_selected_card_bounds Φ sc.n h₀ hHLe2
  obtain ⟨s₁, hA₁⟩ := hE hx (hSt.mono hx (by omega) (by omega) le_rfl) hN hX hHyp hUnitNondegenerate hUUpper3 hSizePos2 hRLeTheta hD0 hD6
    hONonneg hoLeInvSqrt hDeltaLower3 hδ1 hDeltaOneNonneg hDeltaLeOne2 hNuNonneg3 hNuSqLe2 hDistAux2 hEqLog hExpBound5 he'' hLogSumLe7
  have hCardLeThetaPow : ((2 ^ (h₀ + 1) * Fintype.card (GridParameters Φ (1 / 20) sc.n) : ℕ) : ℝ) ≤ Θ ^ 40 := by
    push_cast; rw [hPhiBound, pow_succ]; exact PlateauNumericalBounds.prod_le_pow_forty hΘ (by positivity) hP (by positivity) hM hNNonneg hnLeTheta
  have hPowDefect := admissibleDefect.pow (j := 40) hx (by norm_num) hCardLeThetaPow
    (hSt.mono (c' := c₂ * 40) (C₀' := C₂) hx (by omega) (by omega) le_rfl)
  have hTPowLeUShift : sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U - Θ ^ 20 := by
    linarith only [hUnitNondegenerate, hThetaPowLeT 20 (by norm_num), pow_nonneg hThetaNonneg3 20]
  have hUShiftLeTPow : U - Θ ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by linarith only [hUUpper3, pow_nonneg hThetaNonneg3 20]
  have hSumNonneg : 0 ≤ (segmentDegree (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (GridParameters Φ (1 / 20) sc.n) * shiftedLevelCount (1 / 20) sc.n * (deltaScaled + 1) :=
    add_nonneg (mul_nonneg (by positivity) hD0) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by linarith only [hOneLe]) hHPos.le) (by positivity)) (by positivity)) (by linarith only [hDeltaScaledNonneg]))
  have hTotalLeThetaPow : (segmentDegree (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (GridParameters Φ (1 / 20) sc.n) * shiftedLevelCount (1 / 20) sc.n * (deltaScaled + 1) ≤ h * Θ ^ 40 := by
    rw [PlateauNumericalBounds.cast_width_one_twentieth, PlateauNumericalBounds.cast_extended_width_one_twentieth, hPhiBound]
    exact PlateauNumericalBounds.dist2 hΘ hOneLe hCScaledLeN hnLeTheta (by positivity) hM hHPos.le hD0 hD6 hDeltaScaledNonneg hDistAux2
  have hErrTermNonneg : 0 ≤ Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) hONonneg) (mul_nonneg (by norm_num) (Real.rpow_nonneg hTPos.le _))
  have hErrTermLeTPow : Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := PlateauNumericalBounds.scaled_error_le_inv_sqrt hTenPowLeT hΘ hThetaSixLe hONonneg hoLeInvSqrt
  have hSqrtScaledNonneg : 0 ≤ Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) := Real.sqrt_nonneg _
  have hSqrtScaledLeOne : Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) ≤ 1 := PlateauNumericalBounds.sqrt_four_hundred_mul_le_one hP1 hKs
  have hEDoublePrimeLeEq : e'' ≤ eq := by omega
  have hEDoublePrimeLogBound : (e'' : ℝ) * Real.log 2 ≤ bound12 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hEDoublePrimeLeEq) (Real.log_nonneg one_le_two)) hEqLog
  obtain ⟨e', heSpec, heBound, s₂, hA₂⟩ := hS hx hPowDefect (fun α => wide_unit_profile_withinBounds hN α) le_rfl hTPowLeUShift hUShiftLeTPow
    (by positivity) le_rfl hSumNonneg hTotalLeThetaPow hErrTermNonneg hErrTermLeTPow hSqrtScaledNonneg hSqrtScaledLeOne hEDoublePrimeLogBound (by omega) hNotMaxIdeal s₁
  have hEPrimeLower : 7 * sc.n + (G + 1) * sc.n ≤ e' := by linarith only [hG, heBound]
  have hEPrimeLeEq : e' ≤ eq := le_trans heSpec hEDoublePrimeLeEq
  have hqz : Real.log ((2 ^ e' : ℕ) : ℝ) ≤ eq * Real.log 2 := by
    push_cast; rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hEPrimeLeEq) (Real.log_nonneg one_le_two)
  have hEqLogNonneg : (0 : ℝ) ≤ eq * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have hWApplied := (hW (w := w) (M := 0) (m := sc.n) (U := U - Θ ^ 20 - Θ ^ 40 + 30 * Real.log sc.T) hx
    (hSt.mono hx (by omega) (by omega) (Nat.zero_le _)) le_rfl
    (by linarith only [hUUpper3, htT, hLogTLeTheta, hThetaScaledLeT, pow_nonneg hThetaNonneg3 20, pow_nonneg hThetaNonneg3 40, hTRootNonneg]))
  have hELeInvTPow : sc.e ≤ (sc.T ^ cConst)⁻¹ := he.trans (inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hTGeOne (by omega)))
  have hLogPowTwoLower : 5 * sc.n * Real.log 2 ≤ Real.log ((2 ^ e' : ℕ) : ℝ) := by
    push_cast; rw [Real.log_pow]
    have h5 : 5 * sc.n ≤ e' := le_trans (by omega) (le_trans (Nat.le_add_right _ _) hEPrimeLower)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (Real.log_nonneg one_le_two)
  have hOneLeEqLog : 1 ≤ (eq : ℝ) * Real.log 2 := by
    have hTwoLeEq : (2 : ℝ) ≤ eq := by exact_mod_cast (le_trans hSt.step.hNBound5 hneq)
    linarith only [mul_le_mul hTwoLeEq hLogTwoLower.le (by norm_num) (Nat.cast_nonneg eq)]
  have hScaleProdCard : (Fintype.card (GridParameters Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) =
      Fintype.card (Φ × Fin (sc.n + 1)) * (1200 * sc.n + 1) * 2 ^ h₀ := by
    rw [Fintype.card_prod (GridParameters Φ (1 / 20) sc.n), Fintype.card_fin]; push_cast; rw [hPhiBound]
  have hct := PlateauNumericalBounds.height_bound_of_offdiag hΘ (by positivity) hM hNNonneg hnLeTheta (by positivity) hP hEqLogNonneg hEqLogLeTheta
  have hCardEqLogBound : (Fintype.card (GridParameters Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    rw [hScaleProdCard]; linarith only [hct, hThetaPowLeT 110 (by norm_num), hTRootNonneg]
  have hCardEqLogLeT : (Fintype.card (GridParameters Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) * (eq * Real.log 2) ≤ sc.T :=
    le_trans hCardEqLogBound (by linarith only [htT, hTRootNonneg])
  have hThetaPowLeHalfT2 : (Θ ^ 40) ^ 4 ≤ sc.T / 2 := by
    rw [← pow_mul]; linarith only [hThetaPowLeT 160 (by norm_num), htT, hTRootNonneg]
  have hdk := PlateauNumericalBounds.scaled_mul_add_le_mul hΘ (by positivity) hP hSumNonneg hTotalLeThetaPow hOneLeH (hThetaPowLeT 41 (by norm_num))
  have hHTPowLeHTSq : h * sc.T ^ (1 / 1000 : ℝ) ≤ h * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [htT, hTRootNonneg, hTLeTSq]) hHPos.le
  have hScaledSumBound : 2 ^ h₀ * ((segmentDegree (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (GridParameters Φ (1 / 20) sc.n) * shiftedLevelCount (1 / 20) sc.n * (deltaScaled + 1) + h) ≤
      h * sc.T ^ 2 / 10 ^ 10 := by
    have hXLower2 : 0 ≤ 2 ^ h₀ * ((segmentDegree (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (GridParameters Φ (1 / 20) sc.n) * shiftedLevelCount (1 / 20) sc.n * (deltaScaled + 1) + h) :=
      mul_nonneg (by positivity) (add_nonneg hSumNonneg hHPos.le)
    linarith only [hdk, hHTPowLeHTSq, hXLower2]
  have hLogTwoPowUpper : Real.log ((2 ^ e' : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 := by
    linarith only [hqz, hEqLogLeTheta, hLogTLeTheta, hUnitNondegenerate, hThetaScaledLeT, hThetaPowLeT 20 (by norm_num), hThetaPowLeT 40 (by norm_num), hTRootNonneg]
  have hh₀ : (h₀ : ℝ) ≤ Θ := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) hP
  have hConstLeTheta : (cConst : ℝ) ≤ Θ := by linarith only [hSumLeN, hnLeTheta, Nat.cast_nonneg (α := ℝ) cf]
  have hConstLogTLeThetaSq : ((cConst : ℝ) + 60 + 30 * h₀) * Real.log sc.T ≤ 91 * Θ ^ 2 := by
    calc ((cConst : ℝ) + 60 + 30 * h₀) * Real.log sc.T ≤ (91 * Θ) * Θ :=
          mul_le_mul (by linarith only [hConstLeTheta, hh₀, hΘ]) hLogTLeTheta hLogTNonneg (by linarith only [hΘ])
      _ = 91 * Θ ^ 2 := by ring
  have hLogSumLeUShift : 3 * sc.n * Real.log sc.Y + (cConst + 60 + 30 * h₀) * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 := by
    linarith only [hSt.hSymm, hScaleLeTheta, hConstLogTLeThetaSq, hUnitNondegenerate, hThetaScaledLeT, hThetaPowLeT 20 (by norm_num), hThetaPowLeT 40 (by norm_num), hThetaPowLeT 2 (by norm_num), hTRootNonneg]
  have hUt : U - Θ ^ 20 - Θ ^ 40 + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    linarith only [hUUpper3, hLogTLeTheta, hThetaScaledLeT, pow_nonneg hThetaNonneg3 20, pow_nonneg hThetaNonneg3 40, hTRootNonneg]
  obtain ⟨s₃, hsSpec⟩ := hSpec hScaleOk hELeInvTPow hWApplied.1 (fun α => binaryDyadicLayers_withinBounds h₀ (fun x => wide_unit_profile_withinBounds hN x) α)
    hN.h_pos hN.one_le_r hHLe2 hLogPowTwoLower hqz hOneLeEqLog hWApplied.2 hCardEqLogBound hBalance hThetaPowLeHalfT2 hCardEqLogLeT hScaledSumBound hLogTwoPowUpper hLogSumLeUShift hUt s₂
  have hUApplied := hU (w := w) (M := 0) (m := sc.n) (k₀ := 0)
    (U := U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T + 30 * Real.log sc.T) hx
    (hSt.mono hx (by omega) (by omega) (Nat.zero_le _)) le_rfl
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith only [hSt.hScaleLower5]) le_rfl
    (by linarith only [hUUpper3, hLogTLeTheta, hThetaScaledLeT, pow_nonneg hThetaNonneg3 20, pow_nonneg hThetaNonneg3 40, hTRootNonneg, hLogTNonneg])
  have hef : sc.e ≤ (sc.T ^ cf)⁻¹ := he.trans (inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hTGeOne (by omega)))
  have hLogEightEq : Real.log (8 * Real.exp (-((0 : ℤ) * η))) = 3 * Real.log 2 := by
    simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hLogTwoPowLower : (sc.n * Real.log (8 * Real.exp (-((0 : ℤ) * η))) + sc.n : ℝ) ≤ Real.log ((2 ^ e' : ℕ) : ℝ) := by
    rw [hLogEightEq]; push_cast; rw [Real.log_pow]
    have h7 : ((7 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ (e' : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (Nat.le_add_right _ _) hEPrimeLower) (Real.log_nonneg one_le_two)
    push_cast at h7
    linarith only [h7, mul_le_mul_of_nonneg_left hLogTwoLower.le hNNonneg, hNNonneg]
  have hAllSLogLower : ∀ s ≤ sc.n, (sc.n * Real.log (8 * Real.exp (-((0 : ℤ) * η))) + sc.n : ℝ) ≤
      ((6 * sc.n + (G + 1) * s : ℕ) : ℝ) * Real.log 2 := by
    intro s hs
    rw [hLogEightEq]; push_cast
    have : (6 * sc.n : ℝ) * Real.log 2 ≤ (6 * sc.n + (G + 1) * s) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ (G + 1) * s := by positivity
                                     linarith only [this]) (Real.log_nonneg one_le_two)
    linarith only [this, mul_le_mul_of_nonneg_left hLogTwoLower.le hNNonneg, hNNonneg]
  have hTFourLeTwoPowN : sc.T ^ 4 ≤ (2 : ℝ) ^ sc.n := by
    have hq : 1000 * Real.log sc.T ≤ Real.log sc.T ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right hTBound2 hLogTNonneg]
    have hl : Real.log (sc.T ^ 4) ≤ Real.log ((2 : ℝ) ^ sc.n) := by
      rw [Real.log_pow, Real.log_pow]; push_cast
      linarith only [hLogTSqLeN, hq, hLogTNonneg, mul_le_mul_of_nonneg_left hLogTwoLower.le hNNonneg]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hl
  have hPowTwoTBound : ∀ s ≤ sc.n, (2 : ℝ) ^ (6 * sc.n + (G + 1) * s) * sc.T ^ 4 ≤ ((2 ^ e' : ℕ) : ℝ) := by
    intro s hs
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have hMulSLeMulN : (G + 1) * s ≤ (G + 1) * sc.n := Nat.mul_le_mul_left _ hs
    have hle : 6 * sc.n + (G + 1) * s + sc.n ≤ e' := by linarith only [hMulSLeMulN, hEPrimeLower]
    calc (2 : ℝ) ^ (6 * sc.n + (G + 1) * s) * sc.T ^ 4 ≤ 2 ^ (6 * sc.n + (G + 1) * s) * 2 ^ sc.n :=
          mul_le_mul_of_nonneg_left hTFourLeTwoPowN (by positivity)
      _ = 2 ^ (6 * sc.n + (G + 1) * s + sc.n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ e' := pow_le_pow_right₀ (by norm_num) hle
  have hOneLeNReal : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hOneLeTheta2) hN1
  have hOneLeN : 1 ≤ N := by exact_mod_cast hOneLeNReal
  have hCardLogBound : (Fintype.card (TaggedSmallIndex Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 10 ^ 5 : ℝ) := by
    have e1 := mul_le_mul_of_nonneg_right hNondegL hEqLogNonneg
    have e2 : Θ ^ 110 ≤ Θ ^ 1000 := pow_le_pow_right₀ hOneLeTheta2 (by norm_num)
    linarith only [e1, hct, e2, hps, Real.rpow_nonneg hTPos.le (1 / 10 ^ 5 : ℝ)]
  have hNCardLogBound2 : (N * Fintype.card (TaggedSmallIndex Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_assoc]; exact PlateauNumericalBounds.mul_le_rpow_one_div_thousand hTGeOne (Nat.cast_nonneg _) hN2 (mul_nonneg (by positivity) hEqLogNonneg) hCardLogBound
  have hNCardLogBound : (N * Fintype.card (TaggedSmallIndex Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T := le_trans hNCardLogBound2 (by linarith only [htT, hTRootNonneg])
  have hNLeT : (N : ℝ) ≤ sc.T := by
    refine le_trans hN2 ?_
    have := Real.rpow_le_rpow_of_exponent_le hTGeOne (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hThetaPowLeHalfT : (Θ ^ 40) ^ 4 + sc.T⁻¹ ≤ sc.T / 2 := by
    rw [← pow_mul]; have := inv_le_one_of_one_le₀ hTGeOne
    linarith only [hThetaPowLeT 160 (by norm_num), htT, hTRootNonneg, this, hTenLeT]
  have hSquareLeN : ((Θ ^ 40) ^ 4 + sc.T⁻¹) ^ 2 ≤ N := PlateauNumericalBounds.sq_theta_pow_add_inv_le hΘ hTGeOne hN1
  have hErrBoundNonneg : 0 ≤ 800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc :=
    add_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by positivity)
      (add_nonneg (Real.sqrt_nonneg _) hη.le)) (Real.sqrt_nonneg _))) hO1Nonneg
  have hErrorEstimate3 : 800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc ≤ 2 := PlateauNumericalBounds.combined_sqrt_error_le_two hP1 hη.le hEtaLeSqrtErr hKs hsr hKr hO1LeOne
  have hTailTermNonneg : 0 ≤ Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹ :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) hErrTermNonneg) (Real.rpow_nonneg hTPos.le _))
      (mul_nonneg (by norm_num) (inv_nonneg.mpr hTPos.le))
  have hErrorLeOne3 : Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹ ≤ 1 :=
    PlateauNumericalBounds.amplified_error_le_one hTenPowLeT hΘ hThetaSixLe hErrTermNonneg hErrTermLeTPow
  have hStepResult := ShiftedWeightEnergy.shifted_expansion_energy_estimate hScaleOk hOneLeH hSt.etaPos (hSt.step.scaleEta_pos_le_one.trans_eq (by norm_num)) hErrBoundNonneg s₃
  have hCardLeThetaFour : (Fintype.card (TaggedSmallIndex Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) ≤ Θ ^ 4 := by
    have e1 : (Fintype.card (Φ × Fin (sc.n + 1)) : ℝ) * (1200 * sc.n + 1) * 2 ^ h₀ ≤ Θ * (1201 * Θ) * Θ := by
      gcongr; linarith only [hnLeTheta, hOneLeTheta2]
    have e2 : Θ * (1201 * Θ) * Θ ≤ Θ ^ 4 := by
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      have : Θ * (1201 * Θ) * Θ = 1201 * Θ ^ 3 := by ring
      rw [this, show Θ ^ 4 = Θ ^ 3 * Θ by ring]
      linarith only [mul_le_mul_of_nonneg_left (show (1201 : ℝ) ≤ Θ by linarith only [hTenSevenLeTheta]) h3]
    linarith only [hNondegL, e1, e2]
  have hAuxBound2 := PlateauNumericalBounds.norm2 hTenPowLeT hΘ hps htT hOneLeNReal hN2 (Nat.cast_nonneg _) hCardLeThetaFour hNNonneg
    (by linarith only [hThousandNLeTheta, hΘ]) hErrBoundNonneg hErrorEstimate3 hTailTermNonneg hErrorLeOne3 hLogTNonneg hLogTLeTheta
  have hlg := PlateauNumericalBounds.scaled_pow_mul_log_le_mul_sq hTenPowLeT hTPowLeH
  have hLogHTSqNonneg : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hOneLeH (one_le_pow₀ hTGeOne))
  have hNScaledBound : (N : ℝ) * (2 ^ h₀ * ((segmentDegree (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (GridParameters Φ (1 / 20) sc.n) * shiftedLevelCount (1 / 20) sc.n * (deltaScaled + 1) + h) +
      sc.T ^ 6 * Real.log (h * sc.T ^ 2)) + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    have hXLower2 : 0 ≤ 2 ^ h₀ * ((segmentDegree (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (GridParameters Φ (1 / 20) sc.n) * shiftedLevelCount (1 / 20) sc.n * (deltaScaled + 1) + h) :=
      mul_nonneg (by positivity) (add_nonneg hSumNonneg hHPos.le)
    refine PlateauNumericalBounds.replicated_cost_le_scaled_height hTGeOne (Nat.cast_nonneg _) hNLeT hXLower2 ?_ hLogHTSqNonneg hlg
    have hTPowLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by linarith only [htT, hTRootNonneg]
    calc _ ≤ (2 ^ h₀ * ((segmentDegree (1 / 20) sc.n + 1) * D +
          C * h * Fintype.card (GridParameters Φ (1 / 20) sc.n) * shiftedLevelCount (1 / 20) sc.n * (deltaScaled + 1) + h) * 10 ^ 150) * sc.T := by
          have := mul_le_mul_of_nonneg_left (show (10 : ℝ) ^ 20 ≤ 10 ^ 150 by norm_num) (mul_nonneg hXLower2 hTPos.le)
          linarith only [this]
      _ ≤ (h * sc.T ^ (1 / 1000 : ℝ)) * sc.T := mul_le_mul_of_nonneg_right hdk hTPos.le
      _ ≤ (h * sc.T) * sc.T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTPowLeT hHPos.le) hTPos.le
      _ = h * sc.T ^ 2 := by ring
  have hOneLeErrBound : 1 ≤ (800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc) * Real.sqrt (Fintype.card (TaggedSmallIndex Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1))) +
      Real.sqrt (Fintype.card (TaggedSmallIndex Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) * (sc.n + 1)) +
      (Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹) := by
    have hs1 : 1 ≤ Real.sqrt (Fintype.card (TaggedSmallIndex Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) * (sc.n + 1)) := by
      rw [Real.one_le_sqrt]; exact one_le_mul_of_one_le_of_one_le hLamBound (by linarith only [hNNonneg])
    have := mul_nonneg hErrBoundNonneg (Real.sqrt_nonneg (Fintype.card (TaggedSmallIndex Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ))
    linarith only [hs1, this, hTailTermNonneg]
  have hLogPowTwoUpper : Real.log ((2 ^ e' : ℕ) : ℝ) + 40 * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T := by
    linarith only [hqz, hEqLogLeTheta, hLogTLeTheta, hUnitNondegenerate, hThetaScaledLeT, hThetaPowLeT 20 (by norm_num), hThetaPowLeT 40 (by norm_num), hTRootNonneg]
  have hCfLogSumBound : 3 * sc.n * Real.log sc.Y + (cf + 60) * Real.log sc.T ≤
      U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T := by
    have hcf : (cf : ℝ) ≤ Θ := by linarith only [hSumLeN, hnLeTheta, Nat.cast_nonneg (α := ℝ) cConst]
    have hCfLogTLeThetaSq : ((cf : ℝ) + 60) * Real.log sc.T ≤ 61 * Θ ^ 2 := by
      calc ((cf : ℝ) + 60) * Real.log sc.T ≤ (61 * Θ) * Θ :=
            mul_le_mul (by linarith only [hcf, hΘ]) hLogTLeTheta hLogTNonneg (by linarith only [hΘ])
        _ = 61 * Θ ^ 2 := by ring
    linarith only [hSt.hSymm, hScaleLeTheta, hCfLogTLeThetaSq, hUnitNondegenerate, hThetaScaledLeT, hLogTLeTheta, hThetaPowLeT 20 (by norm_num), hThetaPowLeT 40 (by norm_num),
      hThetaPowLeT 2 (by norm_num), hTRootNonneg]
  have hShiftedUUpper : U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    linarith only [hUUpper3, hLogTLeTheta, hThetaScaledLeT, pow_nonneg hThetaNonneg3 20, pow_nonneg hThetaNonneg3 40, hTRootNonneg, hLogTNonneg]
  have hTSixLogLeH : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 ≤ h := by
    have hTSqPos : 0 < sc.T ^ 2 := by positivity
    have : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 * sc.T ^ 2 ≤ h * sc.T ^ 2 := by
      have e : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 * sc.T ^ 2 = sc.T ^ 8 * Real.log (h * sc.T ^ 2) * 10 ^ 12 := by ring
      rw [e]; exact hlg
    exact le_of_mul_le_mul_right this hTSqPos
  haveI := selected_pairs_nonempty (r := sc.n) hHLe2
  haveI : Nonempty (TaggedSmallIndex Φ (1 / 20) sc.n h₀) := inferInstanceAs (Nonempty (Φ × _))
  obtain ⟨S', hSizeSpec⟩ := hSizeP (e := fun s => 6 * sc.n + (G + 1) * s) N
    (E := 10 ^ 12 * (C + 1) * (baseHeight + sc.n * deltaScaled + sc.n)) (ρ := sc.n)
    (o' := Real.sqrt N * Θ ^ 200 * (o + sc.T ^ (-(9 / 10 : ℝ))))
    (ε' := 10 ^ 12 * (C + 1) * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)))
    hScaleOk hef hUApplied.1 (fun α => selected_shifted_weights_withinBounds hSt.etaPos (hSt.step.scaleEta_pos_le_one.trans_eq (by norm_num)) le_rfl α)
    hN.h_pos hLogTwoPowLower hqz hOneLeEqLog hUApplied.2 hAllSLogLower hPowTwoTBound hBalance hOneLeN hNCardLogBound2 hNCardLogBound hNLeT hThetaPowLeHalfT hSquareLeN hAuxBound2 hNScaledBound hOneLeErrBound hLogPowTwoUpper hCfLogSumBound hShiftedUUpper
    (by rw [PlateauNumericalBounds.cast_width_one_twentieth, PlateauNumericalBounds.cast_extended_width_one_twentieth, hPhiBound]
        exact PlateauNumericalBounds.replicated_plateau_height_le hP1 hOneLeNReal hM1 hn2 hOneLe hHPos hD0 hErrBound10 hNonneg14 hDeltaScaledNonneg hLen hLogHTSqNonneg hTSixLogLeH)
    (PlateauNumericalBounds.plateau_sqrt_cost_le hOneLeNReal hLamBound hn2 (by exact_mod_cast hneq) hEqLogNonneg (by linarith only [mul_le_mul_of_nonneg_left hLogTwoLt.le (Nat.cast_nonneg (α := ℝ) eq), Nat.cast_nonneg (α := ℝ) eq])
      hErrBoundNonneg hErrorEstimate3 hTailTermNonneg hErrorLeOne3 hTBound2 hnn)
    (PlateauNumericalBounds.final_error_le_sqrt_mul_theta_pow hTenPowLeT hΘ hThetaSixLe hOneLeNReal hONonneg)
    (PlateauNumericalBounds.combined_sqrt_error_le_mul hK0 hP1 hη.le hEtaLeSqrtErr hsr hO1Nonneg hOr) s₃ hStepResult
  have hErrorLeSqrtEta : o₁ sc ≤ Real.sqrt η := hO1LeEta.trans hEtaLeSqrt
  have hThetaPowStep : Θ ^ 499 * 100 ≤ Θ ^ 500 := by
    rw [show Θ ^ 500 = Θ ^ 499 * Θ by ring]; exact mul_le_mul_of_nonneg_left hΘ (by positivity)
  refine ⟨S', dominance_mono_upper_error ?_ ?_ (hSizeSpec _ (hsSpec _ (hA₂ _ (by positivity) hA₁)))⟩
  · have a1 : Θ ^ 20 ≤ Θ ^ 499 := pow_le_pow_right₀ hOneLeTheta2 (by norm_num)
    have a2 : Θ ^ 40 ≤ Θ ^ 499 := pow_le_pow_right₀ hOneLeTheta2 (by norm_num)
    have a3 : Θ ≤ Θ ^ 499 := le_self_pow₀ hOneLeTheta2 (by norm_num)
    linarith only [a1, a2, a3, hThetaPowStep, hLogTLeTheta, pow_nonneg hThetaNonneg3 499]
  · rw [pow_succ]
    exact PlateauNumericalBounds.combined_delta_error_le_mul hK0 hP1 hDeltaLower3 hη.le hEtaLeOne hO1Nonneg hErrorLeSqrtEta

end ZetaTheory.SieveParams.towerOutputBound
