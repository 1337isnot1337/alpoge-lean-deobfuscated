/- Reading edition
Uses band approximants to construct a repeated local product expansion with controlled
errors and valuation domination up to a reduced logarithmic threshold.
-/

module

public import P.Zeta.S.StageSetupAndItsConsequences
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.D.DominatedValuationPredicate
public import P.Zeta.P.PairedResidueBoxTransformations
public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.R.RepeatedStackValuationTransfer
public import P.Zeta.G.GoodModuliForExponentialGridWindows
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.U.UnselectedFactorWittBound
public import P.ZeroEstimates.S.ScalingParameterInequalities

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.GridAssembly.RepeatedDomination

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

set_option maxHeartbeats 800000 in
theorem exists_repeated_dominating_expansion (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
      [Nonempty τ] (M N e : ℕ) (P : τ → WeightSystem) (U : ℝ),
    StageAssembly.StageSetup ce c Θ B x sc h η n m τ M N e P (fun _ => e) U →
    ∀ {D R o ε δ : ℝ}, 0 ≤ D → N * D ≤ h * sc.T → 0 ≤ R → R ≤ Θ ^ 2 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : HasLocalProductExpansion w sc h η P (fun _ => 2 ^ e) D R o ε,
      PrimePowerApproximation.UniformStackApproximation sc (fun α => (P α).toBoundedStep h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) δ →
    ∃ s' : HasLocalProductExpansion w sc h η (fun p : Fin N × τ => P p.2) (fun _ => 2 ^ e) (N * D + h) (Θ ^ 5 * Real.sqrt N)
        (Real.sqrt N * o + 1 / sc.T) (ε + o₁ sc),
      s'.y = replicateFamily N s.y ∧
      PrimePowerApproximation.UniformStackApproximation sc (fun p : Fin N × τ => (P p.2).toBoundedStep h η) s'.y (3 * sc.n * Real.log sc.Y)
        (U - 20 * Real.log sc.T) (δ + o₁ sc) := by
  obtain ⟨cm, hCmSpec⟩ := WeightedStepFiberCompatibility.exists_repeated_stack_transfer
  obtain ⟨ceRight, hRightSpec⟩ := StageAssembly.stage_setup_consequences 0
  obtain ⟨ceSup, hSupSpec⟩ := WeightedStepFiberCompatibility.good_modulus_of_ratio_le_four hH
  refine ⟨max (max ceRight ceSup) cm, fun ce hce => ?_⟩
  obtain ⟨cRight, hTranslationSpec⟩ := hRightSpec ce ((le_max_left _ _).trans ((le_max_left _ _).trans hce))
  obtain ⟨cS, hSharedSpec⟩ := hSupSpec ce ((le_max_right _ _).trans ((le_max_left _ _).trans hce))
  have hCmLeCe : cm ≤ ce := (le_max_right _ _).trans hce
  refine ⟨max (max cRight cS) (1000 * (cm + 200)), fun c hc => ?_⟩
  have hcR : cRight ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hCSLeC : cS ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hThousandMulLeC : 1000 * (cm + 200) ≤ c := (le_max_right _ _).trans hc
  intro Θ B x w sc h η n m τ _ _ _ M N e P U hN D R o ε δ hD0 hND hRNonneg hRLeThetaSq hONonneg hInvTBound hε0 hEpsilonLeOne hDeltaNonneg hU s hS
  have hst := hN.step
  have hScaleConditions := hN.scale9
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hst.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hEtaPos : 0 < η := hst.hEtaPos7
  have hEtaLeTenThousandth : η ≤ 1 / 10000 := hst.scaleEta_pos_le_one
  have hTPowSevenLePowC : sc.T ^ 7 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
  have hh : sc.T ^ c ≤ h := hScaleConditions.hPowLeH
  have hTLePowSeven : sc.T ≤ sc.T ^ 7 := by
    calc sc.T = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 7 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hOneLeH : 1 ≤ h := by linarith
  have hHPos : 0 < h := by linarith
  have hTLeHT : sc.T ≤ h * sc.T := by nlinarith
  have hHLeHT : h ≤ h * sc.T := by nlinarith
  have hOneLeHT : 1 ≤ h * sc.T := by linarith
  have hHTPos : 0 < h * sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hLogTLeLogHT : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hTPos hTLeHT
  have hLogHTLeTheta2 : Real.log (h * sc.T) ≤ Θ := hst.hT
  have hLogTLeTheta : Real.log sc.T ≤ Θ := hLogTLeLogHT.trans hLogHTLeTheta2
  have hHTLePowC : h * sc.T ≤ (h * sc.T) ^ c := by
    calc h * sc.T = (h * sc.T) ^ 1 := (pow_one _).symm
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hOneLeHT (by omega)
  have hTY : sc.T ≤ sc.Y := by
    have h1 := hScaleConditions.lamLower
    have h2 := InfiniteDepthScaling.lo_le_Y sc
    linarith
  have hYPos : 0 < sc.Y := by linarith
  have hTwoLeLogT : 2 ≤ Real.log sc.T := by
    have he : Real.exp 2 ≤ sc.T := by
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1 := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      rw [e2]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) he
  have hTwoLeLogY : 2 ≤ Real.log sc.Y := hTwoLeLogT.trans (Real.log_le_log hTPos hTY)
  have hnn : sc.n = n := hN.n_eq
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hst.hNBound5
  have hNNonneg : (0 : ℝ) ≤ sc.n := by linarith
  have hm : m ≤ sc.n := by
    have h1 : (m : ℝ) ≤ n := hN.mLeN
    rw [hnn]; exact_mod_cast h1
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have hCMulLogHTLeN : (c : ℝ) * Real.log (h * sc.T) ≤ sc.n := by rw [hnn]; exact hN.logScaleLeN
  have hCSCastLeC : (cS : ℝ) ≤ c := by exact_mod_cast hCSLeC
  have hCSLogTLeCLogHT : (cS : ℝ) * Real.log sc.T ≤ c * Real.log (h * sc.T) :=
    mul_le_mul hCSCastLeC hLogTLeLogHT hLogTNonneg (Nat.cast_nonneg c)
  have hNLogYLeTheta : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.hSymm
  have hTwoNLeNLogY : (sc.n : ℝ) * 2 ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left hTwoLeLogY hNNonneg
  have hV : Θ ^ (cm + 200) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ (cm + 200)) ^ (1000 : ℕ) ≤ sc.T := by
      rw [← pow_mul, mul_comm]
      exact (pow_le_pow_right₀ hOneLeTheta hThousandMulLeC).trans hst.pow_le
    have h2 := Real.rpow_le_rpow (pow_nonneg (pow_nonneg hThetaNonneg _) _) h1
      (by positivity : (0 : ℝ) ≤ ((1000 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (pow_nonneg hThetaNonneg _) (by norm_num)] at h2
    have e : ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) := by norm_num
    rwa [e] at h2
  have hsq : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt hTPos.le
  have hTenLeSqrtT : (10 : ℝ) ≤ Real.sqrt sc.T := by nlinarith [Real.sqrt_nonneg sc.T]
  have hTs : sc.T ^ (1 / 1000 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hTRpowLeQuarterT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 4 := by
    have h4 := mul_le_mul_of_nonneg_left hTenLeSqrtT (Real.sqrt_nonneg sc.T)
    linarith
  have hTenThousandLeThetaSq : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have hScaledThetaLeCube : 10000 * Θ ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_left hTenThousandLeThetaSq hThetaNonneg
    linarith
  have hThetaSqLeCube : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
  have hThetaCubeLePow : Θ ^ 3 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ hOneLeTheta (by omega)
  have hCmThetaLePow : 10 * ((cm : ℝ) + 130) * Θ ≤ Θ ^ (cm + 200) := by
    have h1 : ((cm + 130 : ℕ) : ℝ) < (2 : ℝ) ^ (cm + 130) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (cm + 130) ≤ Θ ^ (cm + 130) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : Θ ^ (cm + 130) * Θ ^ 2 ≤ Θ ^ (cm + 200) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hOneLeTheta (by omega)
    push_cast at h1
    have h4 : 10 * Θ ≤ Θ ^ 2 := by nlinarith
    have h5 := mul_le_mul (h1.le.trans h2) h4 (by linarith) (pow_nonneg hThetaNonneg _)
    linarith
  have hCmThetaNonneg : 0 ≤ (cm : ℝ) * Θ := mul_nonneg (Nat.cast_nonneg _) hThetaNonneg
  have hCardTauLeTwiceTheta : (Fintype.card τ : ℝ) ≤ 2 * Θ := hN.card_le
  have hCardTauThetaLeTRpow : (Fintype.card τ : ℝ) * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hCardTauLeTwiceTheta hThetaNonneg
    have h2 := mul_le_mul_of_nonneg_left hHundredLeTheta (sq_nonneg Θ)
    nlinarith [sq_nonneg Θ]
  have hCardTauThetaLeT : (Fintype.card τ : ℝ) * Θ ≤ sc.T := by linarith
  have hRT : R ≤ sc.T / 2 := by linarith
  have hThetaPowLeN : Θ ^ 25 ≤ (N : ℝ) := hN.alphaSizeBound
  have hOneLeThetaPow3 : (1 : ℝ) ≤ Θ ^ 25 := one_le_pow₀ hOneLeTheta
  have hN1 : (1 : ℝ) ≤ N := hOneLeThetaPow3.trans hThetaPowLeN
  have hOneLeN : 1 ≤ N := by exact_mod_cast hN1
  have hNLeT : (N : ℝ) ≤ sc.T := hN.hNLeTwoTheta.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT (show (1 / 2000 : ℝ) ≤ 1 by norm_num))
  have hRSqLeN : R ^ 2 ≤ N := by
    have h1 : R ^ 2 ≤ (Θ ^ 2) ^ 2 := pow_le_pow_left₀ hRNonneg hRLeThetaSq 2
    have h2 : (Θ ^ 2) ^ 2 ≤ Θ ^ 25 := by rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeTheta (by norm_num)
    linarith
  have hTenPowLeTFifth : (10 : ℝ) ^ 10 ≤ sc.T ^ 5 := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ sc.T ^ 5 := pow_le_pow_left₀ (by norm_num) hHundredLeT 5
  have hTFiveLeTC : sc.T ^ 5 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
  have hHTLarge3 : (10 : ℝ) ^ 10 ≤ h * sc.T := by linarith
  have hNDLeScaledHTSq : N * D ≤ (h * sc.T) ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_left hHTLarge3 hHTPos.le
    nlinarith
  have hDLeScaledHTSq : D ≤ (h * sc.T) ^ 2 / 10 ^ 10 := (le_mul_of_one_le_left hD0 hN1).trans hNDLeScaledHTSq
  have hInvEtaLeTheta : η⁻¹ ≤ Θ := hst.eta
  have hExpEtaBound : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right hEtaLeTenThousandth h3.le]
  have hLogOnePointEightPos : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have hLogOnePointEightLeSubOne : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hCeilLtDivAddOne : ((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [MatrixExpBound.topScaleIndex]; exact Int.ceil_lt_add_one _
  have hDivLeCeil : Real.log 1.8 / η ≤ ((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) := by rw [MatrixExpBound.topScaleIndex]; exact Int.le_ceil _
  have hCeilMulEtaBound : ((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right hCeilLtDivAddOne hEtaPos
    have e : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have hCeilCastPos : (0 : ℝ) < ((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos hLogOnePointEightPos hEtaPos) hDivLeCeil
  have hCeilNonneg : (0 : ℤ) ≤ MatrixExpBound.topScaleIndex η := by
    have : (0 : ℤ) < MatrixExpBound.topScaleIndex η := by exact_mod_cast hCeilCastPos
    omega
  have hExpCeilMulEtaBound : Real.exp (((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) :=
          Real.exp_le_exp.mpr hCeilMulEtaBound
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have hCeilLeThetaAddOne : ((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) ≤ Θ + 1 := by
    have : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hEtaPos.le) (by linarith)
    linarith
  obtain ⟨approximation, -, -, rat⟩ := hTranslationSpec c hcR Θ B x w sc h η n m τ M N e P (fun _ => e) U hHPos hEtaPos (by linarith) hN
  have hLogFiveLeFour : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
  have hLogFiveNonneg : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlo : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right hn2 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
    linarith
  have hAdjustedULeRoot : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hULogShiftLeQuarterT : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T / 4 := hAdjustedULeRoot.trans hTRpowLeQuarterT
  have sup := hSharedSpec c hCSLeC B x w sc h η m 0 (MatrixExpBound.topScaleIndex η) (3 * sc.n * Real.log sc.Y)
    (U - 10 * Real.log sc.T + 30 * Real.log sc.T) hScaleConditions approximation hEtaPos (by linarith) hCeilNonneg
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hScaleConditions.hLowScale)
    (hExpCeilMulEtaBound.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm hlo hULogShiftLeQuarterT
  obtain ⟨α₀⟩ := hN.nonempty
  have hE : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ (2 : ℝ) ^ e := hN.hProductLeTwoPowE α₀
  have hLogSumLeELogTwo : 3 * (sc.n : ℝ) * Real.log sc.Y + c * Real.log (h * sc.T) ≤ e * Real.log 2 := by
    have h1 := Real.log_le_log (mul_pos (pow_pos hYPos _) (pow_pos hHTPos _)) hE
    rw [Real.log_mul (pow_pos hYPos _).ne' (pow_pos hHTPos _).ne'] at h1
    simp only [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hMLogFiveLeFourN : (m : ℝ) * Real.log 5 ≤ sc.n * 4 :=
    (mul_le_mul_of_nonneg_right hm' hLogFiveNonneg).trans (mul_le_mul_of_nonneg_left hLogFiveLeFour hNNonneg)
  have hLogSumLeThreeNLogY : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by linarith
  have hlq : Real.log (((2 ^ e : ℕ)) : ℝ) = e * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hle : (e : ℝ) * Real.log 2 ≤ Θ := hN.hELogTwoLeTheta
  have hTRpowDivTenLeU : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U := hN.hULower8
  have hErrorLeInvTPow : sc.e ≤ (sc.T ^ cm)⁻¹ := by
    rw [hScaleConditions.eEq]; exact inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT hCmLeCe)
  have hYLeRAddOAddOne : familyNorm s.y ≤ R + o + 1 := (UnselectedFactorBounds.unselectedFactor_le_of_wittInputs hRNonneg hONonneg s.rat).trans (by linarith)
  have hσ1 : 1 ≤ Fintype.card τ := Fintype.card_pos
  have hLogSumLeUSubTenLogT : 3 * sc.n * Real.log sc.Y + ((cm : ℝ) + 30) * Real.log sc.T ≤ U - 10 * Real.log sc.T := by
    have h1 := mul_le_mul_of_nonneg_left hLogTLeTheta (by positivity : (0 : ℝ) ≤ (cm : ℝ) + 40)
    linarith
  obtain ⟨s', hApproxSpec, hab⟩ := hCmSpec (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0)
    (k₁ := MatrixExpBound.topScaleIndex η) (lo := 3 * sc.n * Real.log sc.Y) (U := U - 10 * Real.log sc.T)
    (zc := (m : ℝ) * Real.log 5 + cS * Real.log sc.T) (z := Θ) (σ := τ) (P := P) (q := fun _ => 2 ^ e)
    (D := D) (R := R) (o := o) (ε := ε) (S := (h * sc.T) ^ 2) (S₁ := sc.T) (deltaR := 1 / sc.T) N
    (ν := R + o + 1) approximation hErrorLeInvTPow sup hN.hPWithinBounds
    (fun _ => by show _ ≤ Real.log (((2 ^ e : ℕ)) : ℝ); rw [hlq]; linarith)
    (fun _ => by show Real.log (((2 ^ e : ℕ)) : ℝ) ≤ Θ; rw [hlq]; exact hle) hOneLeTheta hCardTauThetaLeTRpow rat hRT hCardTauThetaLeT hDLeScaledHTSq
    (fun _ => by show Real.log (((2 ^ e : ℕ)) : ℝ) + _ ≤ _; rw [hlq]; linarith)
    hLogSumLeUSubTenLogT (by linarith) hAdjustedULeRoot hOneLeN hNLeT hNDLeScaledHTSq hRSqLeN (by linarith) hσ1 s hYLeRAddOAddOne
  have hD' : (N : ℝ) * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) ≤ N * D + h := by
    have h1 : Real.log ((h * sc.T) ^ 2) ≤ 2 * sc.T := by
      rw [Real.log_pow]; push_cast; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hTPos.le 5)
    have h3 : sc.T ^ 5 * (2 * sc.T) ≤ sc.T ^ 7 := by
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ sc.T by linarith) (pow_nonneg hTPos.le 6)
      linarith
    linarith
  have hOLeOne : o ≤ 1 := hInvTBound.trans (Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num))
  have hk : 10 * (R + o + 1 + o + 1) * Real.log sc.T ≤ Θ ^ 5 := by
    have h1 : R + o + 1 + o + 1 ≤ Θ ^ 2 + 4 := by linarith
    have h2 := mul_le_mul h1 hLogTLeTheta hLogTNonneg (by positivity)
    have hThetaCubeMulBound := mul_le_mul_of_nonneg_left hTenThousandLeThetaSq (pow_nonneg hThetaNonneg 3)
    linarith
  have hR' : 10 * Real.sqrt N * (R + o + 1 + o + 1) * Real.log sc.T ≤ Θ ^ 5 * Real.sqrt N := by
    have := mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg (N : ℝ))
    linarith
  obtain ⟨s'', hs''⟩ := WeightedStepFiberCompatibility.HasLocalProductExpansion.mono hD' hR' le_rfl le_rfl s'
  have hab' := hab δ hS
  have hCombineLogSub : U - 10 * Real.log sc.T - 10 * Real.log sc.T = U - 20 * Real.log sc.T := by ring
  rw [hCombineLogSub] at hab'
  refine ⟨s'', by rw [hs'', hApproxSpec], ?_⟩
  rw [hs'']
  exact hab'

end ZetaTheory.DefectVanishesOn.GridAssembly.RepeatedDomination
