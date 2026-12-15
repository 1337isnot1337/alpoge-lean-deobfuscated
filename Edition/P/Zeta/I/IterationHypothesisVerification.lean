/- Reading edition
Proves numeric lemmas on scales and environments, then combines them to show the iteration
hypotheses imply both the truncation and the scaling step hypotheses.
-/

module
public import P.Zeta.I.IterationNumericParameterFacts
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MatrixExpBound.IterationAssembly
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.ProfileFamilyConstruction ZetaTheory.MatrixExpBound

theorem exp_topScale_le {η : ℝ} (hη : 0 < η) (hEtaLe4 : η ≤ 100⁻¹) : Real.exp (topScaleIndex η * η) ≤ 1.9 := by
  have h1 : (topScaleIndex η : ℝ) * η ≤ Real.log 1.8 + η := by
    unfold topScaleIndex
    have h3 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (Real.log 1.8 / η)) hη
    have h2 : Real.log 1.8 / η * η = Real.log 1.8 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  have h3 : Real.exp (topScaleIndex η * η) ≤ 1.8 * Real.exp η := by
    calc Real.exp (topScaleIndex η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h1
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have he : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
  have hA := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) (Real.exp_pos η).le
  have hB := mul_le_mul_of_nonneg_left hEtaLe4 (Real.exp_pos η).le
  norm_num at hA hB h3 ⊢
  nlinarith

theorem approxRegime_of_large_lambda {ω : PrimeWeights2} {h T : ℝ} (hHLe2 : 1 ≤ h) (hTLarge10 : 10 ^ 9 ≤ T) (hT15LeBeta : T ^ 15 ≤ h)
    (hΛ : (h * T) ^ 420 ≤ ω.Λ) : TransferCertificate.ApproxRegime ((h * T) ^ 3) (T ^ 2) (T ^ 2)⁻¹ := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hTLeHMulT : T ≤ h * T := le_mul_of_one_le_left hTPos4.le hHLe2
  have hOneLeHMulT : (1 : ℝ) ≤ h * T := one_le_mul_of_one_le_of_one_le hHLe2 hOneLeT5
  have hTSixteenLeHMulT : T ^ 16 ≤ h * T := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right hT15LeBeta hTPos4.le
  have hHTLeCube : h * T ≤ (h * T) ^ 3 := le_self_pow₀ hOneLeHMulT (by norm_num)
  have hTPowLower4 : T ≤ T ^ 2 := le_self_pow₀ hOneLeT5 (by norm_num)
  have hTSqLePow : T ^ 2 ≤ T ^ 16 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  exact
    { hHundredLe7 := by linarith
      hBase3 := by  linarith
      hScaleLe10 := by  linarith
      hPowMulLe2 := by
        calc (T ^    2) ^ 8 = T ^ 16 := by ring
          _ ≤ _ :=   by linarith
      lo_le2 := by rw [one_div]
      hInvLeOne := inv_le_one_of_one_le₀ (by linarith)
      output := ⟨ω, by
        calc ((h *   T) ^ 3) ^ 140 = (h * T) ^ 420 := by ring
          _ ≤ _ :=   hΛ⟩ }

theorem count_mul_weight_le_one {Θ k ϖ : ℝ} {supportedSet c : ℕ} (hΘ : 2 ≤ Θ) (hCardNe2 : 0 ≤ k)
    (hk : k ≤ 2 * ((Θ ^ 4) ^ supportedSet * Θ ^ 20)) (hVarpiNonneg2 : 0 ≤ ϖ) (hϖ : ϖ ≤ Θ ^ (-((c : ℝ) / 10)))
    (hc : (8 * supportedSet + 21) * 10 ≤ c) : k * (Θ ^ 4) ^ supportedSet * ϖ ≤ 1 := by
  have hThetaNonneg11 : (0 : ℝ) < Θ := by linarith
  have hA : k * (Θ ^ 4) ^ supportedSet ≤ Θ ^ (8 * supportedSet + 21) := by
    calc k * (Θ ^ 4) ^ supportedSet ≤ 2 * ((Θ ^ 4) ^ supportedSet * Θ ^ 20) * (Θ ^ 4) ^ supportedSet := by gcongr
      _ = 2 * Θ ^ (8 * supportedSet + 20) := by rw [← pow_mul]; ring
      _ ≤ Θ * Θ ^ (8 * supportedSet + 20) := by gcongr
      _ = Θ ^ (8 * supportedSet + 21) := by ring
  have hB : Θ ^ (8 * supportedSet + 21) * Θ ^ (-((c : ℝ) / 10)) ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hThetaNonneg11]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    have : ((8 * supportedSet + 21 : ℕ) : ℝ) * 10 ≤ c := by exact_mod_cast hc
    push_cast at this ⊢
    linarith
  calc k * (Θ ^ 4) ^ supportedSet * ϖ ≤ Θ ^ (8 * supportedSet + 21) * Θ ^ (-((c : ℝ) / 10)) :=
        mul_le_mul hA hϖ hVarpiNonneg2 (by positivity)
    _ ≤ 1 := hB

theorem log_two_mul_le_pow_four {Θ k : ℝ} {K : ℕ} (hΘ : 2 ≤ Θ) (hk : 0 < k) (hTwoMulLe2 : 2 * k ≤ Θ ^ K)
    (hK : (K : ℝ) ≤ 3 * Θ) : Real.log (2 * k) ≤ Θ ^ 4 := by
  have hThetaNonneg11 : (0 : ℝ) < Θ := by linarith
  have hLogThetaLeTheta : Real.log Θ ≤ Θ := by have := Real.log_le_sub_one_of_pos hThetaNonneg11; linarith
  have hLogThetaNonneg : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith)
  have hThreeLeThetaSq : (3 : ℝ) ≤ Θ ^ 2 := by nlinarith
  calc Real.log (2 * k) ≤ Real.log (Θ ^ K) := Real.log_le_log (by linarith) hTwoMulLe2
    _ = (K : ℝ) * Real.log Θ := Real.log_pow _ _
    _ ≤ (3 * Θ) * Θ := mul_le_mul hK hLogThetaLeTheta hLogThetaNonneg (by positivity)
    _ ≤ Θ ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hThreeLeThetaSq (sq_nonneg Θ)]

theorem environment_pow_four {supportedSet c : ℕ} {Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {M : ℕ} (hOneLeTheta5 : 1 ≤ Θ) (hc : 4 * supportedSet ≤ c)
    (hE : ScaleBounds7 c Θ sc h η M) : ScaleBounds7 supportedSet (Θ ^ 4) sc h η M := by
  have hThetaNonneg11 : (0 : ℝ) < Θ := by linarith
  have hThetaPow4 : Θ ≤ Θ ^ 4 := le_self_pow₀ hOneLeTheta5 (by norm_num)
  have hEnvAtThreshold := ZetaTheory.WeightedStepFiberCompatibility.ScaleBounds7.mono (show supportedSet ≤ c by omega) hE
  have hEnvMono := ZetaTheory.WeightedStepFiberCompatibility.ScaleBounds7.mono hc hE
  exact { hEnvAtThreshold with
    powerBound2 := by rw [← pow_mul]; exact hEnvMono.powerBound2
    etaLe := by
      have h := hEnvMono.etaLe
      have hh : (Θ ^ 4) ^ (-(supportedSet : ℝ)) = Θ ^ (-((4 * supportedSet : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast Θ 4, ← Real.rpow_mul hThetaNonneg11.le]; congr 1; push_cast; ring
      rw [hh]; exact h
    log_square_le_of_size := hEnvAtThreshold.log_square_le_of_size.trans hThetaPow4
    nLe := hEnvAtThreshold.nLe.trans hThetaPow4
    secondUpperBound := hEnvAtThreshold.secondUpperBound.trans hThetaPow4 }

theorem truncation_hypotheses_of_iteration (supportedSet degree10 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * supportedSet + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (supportedSet + degree10 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : Setup2} {sc : InfiniteDepthScaling} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : IterationHypotheses (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (F : IterationNumericFacts supportedSet c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    TruncationStepHypotheses supportedSet (Θ ^ 4) w sc h η m f (smallWeight Θ) (succIndexVector (thetaPowerCeil supportedSet Θ)) (thetaPowerCeil supportedSet Θ) (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))
    (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) (scaledHeight3 h Θ) (jointJetMatrix supportedSet h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4) := by
  have hHundredLe8 : (100 : ℝ) ≤ Θ := by have := F.hThetaLarge4; norm_num at this; linarith
  have hOneLeTheta5 : (1 : ℝ) ≤ Θ := by linarith
  have hThetaNonneg11 : (0 : ℝ) < Θ := by linarith
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hHLe2 : (1 : ℝ) ≤ h := by simpa using F.T_pow 0 (Nat.zero_le _)
  have hHPos : (0 : ℝ) < h := by linarith
  have hThetaLeT : Θ ≤ sc.T := by simpa using F.hThetaPowLeT7 1 (by omega)
  have hThetaPow4 : Θ ≤ Θ ^ 4 := le_self_pow₀ hOneLeTheta5 (by norm_num)
  have hFourLeThetaCube : (4 : ℝ) ≤ Θ ^ 3 := le_trans (by linarith) (le_self_pow₀ hOneLeTheta5 (by norm_num))
  have hFourThetaLeThetaFourth : 4 * Θ ≤ Θ ^ 4 := by nlinarith only [hFourLeThetaCube, hThetaNonneg11]
  have hEightLeThetaTenth : (8 : ℝ) ≤ Θ ^ 10 := le_trans (by linarith) (le_self_pow₀ hOneLeTheta5 (by norm_num))
  have hcR : (10 ^ 6 : ℝ) ≤ c := by exact_mod_cast (by omega : 10 ^ 6 ≤ c)
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  have hOneLeLogT : 1 ≤ Real.log sc.T := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hCLeThreeTheta : (c : ℝ) ≤ 3 * Θ := by
    linarith only [F.logT2, mul_le_mul_of_nonneg_left hOneLeLogT (Nat.cast_nonneg (α := ℝ) c)]
  have hScaleAux24 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have hLogTwoPos5 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogTwoBound2 : (Θ + 2) * Real.log 2 + 1 ≤ 4 * Θ := by
    linarith only [mul_le_mul_of_nonneg_left hScaleAux24.le (by linarith : (0 : ℝ) ≤ Θ + 2), hHundredLe8]
  have hM2 : (2 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := F.hCardLower
  have hTRpowLower : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have hMLeT3 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (4 * Θ) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    linarith only [h1, F.hMLePow, hTRpowLower]
  have hThreeLeGrowth : (3 : ℝ) ≤ (thetaPowerCeil supportedSet Θ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Θ ^ 4) ^ supportedSet := one_le_pow₀ (one_le_pow₀ hOneLeTheta5)
    have h2 : Θ ≤ Θ ^ 20 := le_self_pow₀ hOneLeTheta5 (by norm_num)
    have h3 := mul_le_mul h1 h2 hThetaNonneg11.le (by positivity)
    linarith only [h3, F.kLowerBound, hHundredLe8]
  have hThetaPowProductEq : (Θ ^ 4) ^ supportedSet * Θ ^ 20 = Θ ^ (4 * supportedSet + 20) := by rw [← pow_mul, ← pow_add]
  have hGrowthLeTwoThetaPow : (thetaPowerCeil supportedSet Θ : ℝ) ≤ 2 * Θ ^ (4 * supportedSet + 20) := hThetaPowProductEq ▸ F.hKLe11
  have hTwoMulLe2 : 2 * (thetaPowerCeil supportedSet Θ : ℝ) ≤ Θ ^ (4 * supportedSet + 21) := by
    calc 2 * (thetaPowerCeil supportedSet Θ : ℝ) ≤ 4 * Θ ^ (4 * supportedSet + 20) := by linarith
      _ ≤ Θ * Θ ^ (4 * supportedSet + 20) := by gcongr; linarith
      _ = Θ ^ (4 * supportedSet + 21) := by ring
  have hGrowthLeTRpow : (thetaPowerCeil supportedSet Θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hK : Θ ^ (4 * supportedSet + 21) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      calc Θ ^ (4 * supportedSet + 21) = Θ ^ (((1000 * (4 * supportedSet + 21) : ℕ) : ℝ) * (1 / 1000 : ℝ)) := by
            rw [← Real.rpow_natCast]; congr 1; push_cast; ring
        _ = (Θ ^ (1000 * (4 * supportedSet + 21))) ^ (1 / 1000 : ℝ) := by
            rw [Real.rpow_mul hThetaNonneg11.le, Real.rpow_natCast]
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) (F.hThetaPowLeT7 _ (by omega)) (by norm_num)
    linarith
  have hTPowLeAuxValue : sc.T ^ supportedSet ≤ (jointJetMatrix supportedSet h Θ : ℝ) := by
    calc sc.T ^ supportedSet = sc.T ^ (supportedSet + 1) / sc.T := by rw [pow_succ]; field_simp
      _ ≤ h / Θ ^ (4 * supportedSet + 10) :=
          div_le_div₀ hHPos.le (F.T_pow _ (by omega))      (by positivity) (F.hThetaPowLeT7 _ (by omega))
      _ ≤ _ := F.hAuxCondition4
  have hθ : (smallWeight Θ : ℝ) = (Θ ^ 10)⁻¹ := by
    rw [smallWeight, Real.coe_toNNReal _ (by positivity), Real.rpow_neg hThetaNonneg11.le,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hFourLeScale : (4 : ℝ) ≤ hAdjacentPair sc G (thetaPowerCeil supportedSet Θ) := by
    have h1 : Θ ^ (1 : ℝ) ≤ Θ ^ ((c : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeTheta5 (by linarith)
    rw [Real.rpow_one] at h1
    linarith [F.lowerBound7]
  have hEtaLe4 : η ≤ 100⁻¹ := by
    have h1 : Θ ^ (-(c : ℝ)) ≤ Θ ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeTheta5 (by linarith)
    rw [Real.rpow_neg_one] at h1
    exact F.etaLe.trans (h1.trans (inv_anti₀ (by norm_num) hHundredLe8))
  have hSqrtLe16 : Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hsq : ∀ x : ℝ, 1 ≤ x → Real.sqrt x ≤ x := fun x hx =>
      (Real.sqrt_le_sqrt (by nlinarith only [hx] : x ≤ x ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    exact hsq _ (by linarith)
  have hTPowLower4 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hOneLeT5 (by norm_num)
  have hSizeLe17 : Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T ^ 2 := by
    calc Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)
        ≤ Θ ^ 3 * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := mul_le_mul_of_nonneg_left hSqrtLe16 (by positivity)
      _ ≤ sc.T * sc.T := mul_le_mul (F.hThetaPowLeT7 3 (by omega)) hMLeT3 (by positivity) (by positivity)
      _ = sc.T ^ 2 := by ring
  have hValLeOne4 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (mul_le_mul_of_nonneg_left hLogTwoBound2 (by positivity)).trans F.hMLePow
  have hLowerAux2 := H.hLogPowLower 0 (Nat.zero_le _)
  rw [Real.log_pow] at hLowerAux2
  have hcc : (supportedSet : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : supportedSet + 1 ≤ c)
  have hl : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  exact {
    ne := inferInstance
    env := by rw [Fintype.card_prod, Fintype.card_fin]; exact environment_pow_four hOneLeTheta5 (by omega) H.env
    hAuxCondition4 := hTPowLeAuxValue
    hWindow2 := H.hWindow2
    joinShiftedUnit := H.joinShiftedUnit
    stage_identity := H.stage_identity
    ratio := exp_topScale_le F.etaPos hEtaLe4
    hTwoHDivLamLeTheta := by
      have hHNeZero : h ≠ 0 := hHPos.ne'
      have hThetaNeZero : Θ ≠ 0 := hThetaNonneg11.ne'
      rw [hθ, scaledHeight3]; exact le_of_eq (by field_simp)
    theta_le := by
      have hThetaParamLeEighth : (smallWeight Θ : ℝ) ≤ 1 / 8 := by rw [hθ, one_div]; exact inv_anti₀ (by norm_num) hEightLeThetaTenth
      exact_mod_cast hThetaParamLeEighth
    kLowerBound := by exact_mod_cast hThreeLeGrowth
    hKLe11 := hGrowthLeTRpow
    inj := by
      intro a b hab
      apply Fin.ext
      simp only [succIndexVector, add_left_inj] at hab
      exact_mod_cast hab
    nodes := by
      intro v
      refine ⟨?_, ?_⟩
      · simp only [succIndexVector]; omega
      · simp only [succIndexVector]; push_cast
        exact_mod_cast (by have := v.isLt; omega : (v : ℕ) + 1 ≤ thetaPowerCeil supportedSet Θ)
    hLogWidth := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < thetaPowerCeil supportedSet Θ)
      have h2 := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 100)
      linarith
    t_pos := NNReal.coe_pos.mp (lt_of_lt_of_le (by positivity) hTPowLeAuxValue)
    logBalancedWordCount_eq_sum := by rw [F.t_eq]; field_simp
    hScaleBound32 := by rw [scaledHeight3]; nlinarith only [hEightLeThetaTenth, hHPos]
    heightBound7 := by
      have h2 : (2 : ℝ) ≤ Θ ^ (4 * supportedSet + 10) := le_trans (by linarith) (le_self_pow₀ hOneLeTheta5 (by omega))
      calc (jointJetMatrix supportedSet h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * supportedSet + 10) := F.heightBound7
        _ ≤ h := by rw [div_le_iff₀ (by positivity)]; nlinarith only [h2, hHPos]
    lowerBound7 := hFourLeScale
    min_le := F.min_le
    hWidthSq := by
      rw [sqrtLogRatio, Real.sq_sqrt]
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by linarith)
    hVarpiNonneg := F.hVarpiNonneg
    hKThetaPowVarpiLeOne := count_mul_weight_le_one (by linarith) (Nat.cast_nonneg _) F.hKLe11 F.hVarpiNonneg F.hVarpi (by omega)
    m_le_n := H.mLeN
    hZcNonneg := H.hZcNonneg
    hScaleCondition5 := H.hScaleCondition5
    floor := by linarith only [hLowerAux2, hl, mul_le_mul_of_nonneg_right hcc hLogTNonneg]
    hLogSumLeLo := by
      have h2 : (supportedSet : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
        mul_le_mul_of_nonneg_right (by linarith) hLogTNonneg
      linarith only [H.floor, h2]
    ceil := by linarith
    logBound2 := by
      have : 0 ≤ (Θ + 2) * Real.log 2 := mul_nonneg (by linarith) hLogTwoPos5.le
      linarith
    valLeOne := hValLeOne4
    mLeN := by
      have hOneLeMReal : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [F.hMSqLeTheta, hOneLeMReal, hThetaPow4]
    hZLeTheta := by linarith
    hLogTwoHnLeTheta := log_two_mul_le_pow_four (by linarith) (by linarith) hTwoMulLe2
      (le_trans (by exact_mod_cast (by omega : 4 * supportedSet + 21 ≤ c)) hCLeThreeTheta)
    rat := approxRegime_of_large_lambda hHLe2 (by have := F.hThetaLarge4; linarith) (F.T_pow 15 (by omega))
      ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hHLe2 hOneLeT5) (by omega)).trans H.env.lambdaLe)
    hDeltaRLeInvT := inv_anti₀ hTPos4 hTPowLower4
    hSizeLeHalfS := by linarith only [hSizeLe17, sq_nonneg sc.T]
    hSizeAddSixLeGPow := by
      have hTFifthLeGFifth : sc.T ^ 5 ≤ sc.G ^ 5 := pow_le_pow_left₀ hTPos4.le sc.threshold_le_half 5
      have hTSqLeTFifth : sc.T ^ 2 ≤ sc.T ^ 5 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
      linarith only [hTFifthLeGFifth, hTSqLeTFifth, hSizeLe17, hTPowLower4, hHundredLeT]
    hSizeDivSqrtCardLeTheta := by
      have hs : 0 < Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Real.sqrt_pos.mpr (by linarith)
      rw [mul_div_right_comm, mul_div_assoc, div_self hs.ne', mul_one]
      have h3 := mul_le_mul_of_nonneg_right hOneLeTheta5 (by positivity : (0 : ℝ) ≤ Θ ^ 3)
      linarith only [h3, hFourLeThetaCube]
    hCardMulZLeS := by linarith only [hValLeOne4, hTRpowLower, hTPowLower4]
    hLogSLeTheta := by
      rw [Real.log_pow]; push_cast
      linarith only [H.env.log_square_le_of_size, hFourThetaLeThetaFourth, hThetaNonneg11]
    hOffsetLeInvSqrtT := by
      have hInvTLeNegHalfPow : sc.T⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      have : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by positivity
      linarith only [hInvTLeNegHalfPow, H.hOLeInvSqrt, this]
    hErrorLeOne4 := by
      have : Θ ^ (-c₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeTheta5
        (by have : (0 : ℝ) ≤ supportedSet := Nat.cast_nonneg _; linarith)
      linarith
    lo_le := by linarith [H.lo_le]
    u_bound := H.u_bound }

theorem scaling_hypotheses_of_iteration (supportedSet degree10 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * supportedSet + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (supportedSet + degree10 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : Setup2} {sc : InfiniteDepthScaling} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : IterationHypotheses (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (F : IterationNumericFacts supportedSet c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    ScalingStepHypotheses degree10 w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) := by
  have hHundredLe8 : (100 : ℝ) ≤ Θ := by have := F.hThetaLarge4; norm_num at this; linarith
  have hOneLeTheta5 : (1 : ℝ) ≤ Θ := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hHLe2 : (1 : ℝ) ≤ h := by simpa using F.T_pow 0 (Nat.zero_le _)
  have hScaleAux24 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have hLogTwoPos5 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogTwoBound2 : (Θ + 2) * Real.log 2 + 1 ≤ 4 * Θ := by
    linarith only [mul_le_mul_of_nonneg_left hScaleAux24.le (by linarith : (0 : ℝ) ≤ Θ + 2), hHundredLe8]
  have hM2 : (2 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := F.hCardLower
  have hTRpowLower : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have hMLeT3 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (4 * Θ) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    linarith only [h1, F.hMLePow, hTRpowLower]
  have hSqrtLe16 : Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hsq : ∀ x : ℝ, 1 ≤ x → Real.sqrt x ≤ x := fun x hx =>
      (Real.sqrt_le_sqrt (by nlinarith only [hx] : x ≤ x ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    exact hsq _ (by linarith)
  have hTPowLower4 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hOneLeT5 (by norm_num)
  have hSizeLe17 : Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T ^ 2 := by
    calc Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)
        ≤ Θ ^ 3 * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := mul_le_mul_of_nonneg_left hSqrtLe16 (by positivity)
      _ ≤ sc.T * sc.T := mul_le_mul (F.hThetaPowLeT7 3 (by omega)) hMLeT3 (by positivity) (by positivity)
      _ = sc.T ^ 2 := by ring
  have hValLeOne4 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (mul_le_mul_of_nonneg_left hLogTwoBound2 (by positivity)).trans F.hMLePow
  have hLowerAux2 := H.hLogPowLower 0 (Nat.zero_le _)
  rw [Real.log_pow] at hLowerAux2
  exact {
    etaPos := F.etaPos
    hLoNonneg3 := H.hZcNonneg.trans H.hScaleCondition5
    hScaleCondition5 := H.hScaleCondition5
    prime_power_scale_of_bounds := H.env.prime_power_scale_of_bounds
    power_bound := H.env.power_bound.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (by omega)))
    hWindow2 := H.hWindow2
    joinShiftedUnit := H.joinShiftedUnit
    stage_identity := H.stage_identity
    floor := by
      have : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hOneLeT5)
      linarith only [hLowerAux2, this, hLogTwoPos5]
    ceil := by linarith
    logBound2 := by
      have : 0 ≤ (Θ + 2) * Real.log 2 := mul_nonneg (by linarith) hLogTwoPos5.le
      linarith
    valLeOne := hValLeOne4
    rat := approxRegime_of_large_lambda hHLe2 (by have := F.hThetaLarge4; have := F.hThetaPowLeT7 1 (by omega); simp at this; linarith)
      (F.T_pow 15 (by omega))
      ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hHLe2 hOneLeT5) (by omega)).trans H.env.lambdaLe)
    hSizeLeHalfS := by linarith only [hSizeLe17, sq_nonneg sc.T]
    hCardMulZLeS := by linarith only [hValLeOne4, hTRpowLower, hTPowLower4]
    u_bound := H.u_bound }

theorem both_hypotheses_of_iteration (supportedSet degree10 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * supportedSet + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (supportedSet + degree10 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : Setup2} {sc : InfiniteDepthScaling} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : IterationHypotheses (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : IterationNumericFacts supportedSet c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (TruncationStepHypotheses supportedSet (Θ ^ 4) w sc h η m f (smallWeight Θ) (succIndexVector (thetaPowerCeil supportedSet Θ)) (thetaPowerCeil supportedSet Θ) (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))
    (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) (scaledHeight3 h Θ) (jointJetMatrix supportedSet h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4)) ∧
    (ScalingStepHypotheses degree10 w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4)) :=
  ⟨truncation_hypotheses_of_iteration supportedSet degree10 cS c₁ hc₁ c hc hm H F, scaling_hypotheses_of_iteration supportedSet degree10 cS c₁ hc₁ c hc hm H F⟩

end ZetaTheory.MatrixExpBound.IterationAssembly
