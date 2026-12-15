/- Reading edition
Obtains admissible approximants and vanishing weights for profiles bounded between zero
and the top scale index when the modulus reaches a prescribed lower bound.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.P.PrimeWindowBandApproximation
public import P.Zeta.B.BandApproximantsToVanishingWeights
public import P.Zeta.L.LogGridStepProfiles
public import P.ZeroEstimates.W.WideScalePowerAndErrorEstimates
public import P.ZeroEstimates.S.ScalingParameterInequalities

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.HalfThresholdStage.TopScaleProfileExistence

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

theorem topScale_profile_existence (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (M m q₃ : ℕ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η M → (m : ℝ) ≤ sc.n →
    sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ →
    ∀ P : WeightSystem, P.withinBounds m 0 (topScaleIndex η) →
      (∀ (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → Real.log Q ≤ Θ →
        ∃ ζ : CellStableFamily w sc Q (P.toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ) ∧
      (∀ (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → Real.log Q ≤ sc.T →
        Nonempty (w.VanishingWeights sc Q (P.toBoundedStep h η))) := by
  obtain ⟨constantValue, hC⟩ := ZetaTheory.SelectedCoordinatePairs.exists_good_prime_window_approx hH
  refine ⟨constantValue, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.vanishing_weights_of_band_approximants hH ce
  refine ⟨max (max constantValue cF) 2, fun c hc => ?_⟩
  have hAuxLeC : constantValue ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hTwoLeC : 2 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η M m q₃ hS hSt hm hQAux P hP
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hS.hPowLeH
  have hhPos : (0 : ℝ) < h := by linarith
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hEtaPos := hSt.hEtaPos7
  have hEtaLe := hSt.scaleEta_pos_le_one
  have hEtaLeOneDivFifty : η ≤ 1 / 50 := hEtaLe.trans (by norm_num)
  have hmN : m ≤ sc.n := by exact_mod_cast hm
  have hSevenLeY : (7 : ℝ) ≤ sc.Y := sc.seven_le_Y
  have hThetaLower := hSt.ge
  have hThetaLeQuarterT : Θ ≤ sc.T / 4 := by
    have h2 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hTwoLeC).trans hSt.pow_le
    nlinarith
  have hCeilLogNonneg : 0 ≤ topScaleIndex η := Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hEtaPos.le)
  have hCeilLogLt : ((topScaleIndex η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := Int.ceil_lt_add_one _
  set K : ℕ := (topScaleIndex η).toNat with hKEq
  have hKIntCast : (K : ℤ) = topScaleIndex η := Int.toNat_of_nonneg hCeilLogNonneg
  have hKRealCast : (K : ℝ) = ((topScaleIndex η : ℤ) : ℝ) := by rw [← hKIntCast]; norm_cast
  have hLogUpper : Real.log 1.8 ≤ 0.7 := by
    have h1 : Real.log 1.8 ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
    linarith [Real.log_two_lt_d9]
  have hLogNonneg : 0 ≤ Real.log 1.8 := Real.log_nonneg (by norm_num)
  have hKLeT : (K : ℝ) ≤ sc.T := by
    have h1 : Real.log 1.8 / η ≤ Real.log 1.8 * Θ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hSt.eta hLogNonneg
    nlinarith
  have hKEtaLeLogAddEta : (K : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right hCeilLogLt hEtaPos
    have h2 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    rw [hKRealCast]; linarith
  have hExpEtaMulSubLeOne : Real.exp η * (1 - η) ≤ 1 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 := Real.exp_pos η
    calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) := by
          apply mul_le_mul_of_nonneg_left _ h2.le; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have hExpEtaUpper : Real.exp η ≤ 1.0002 := by
    have h1 : (0 : ℝ) < 1 - η := by linarith
    nlinarith [Real.exp_pos η]
  have hExpKEtaUpper : Real.exp ((K : ℝ) * η) ≤ 1.81 := by
    calc Real.exp ((K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr hKEtaLeLogAddEta
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.81 := by linarith
  let g : ExtendedGridPoint := ⟨h, η, K, hhPos, hEtaPos, hEtaLeOneDivFifty⟩
  have hW : GridParameters c sc g sc.T :=
    ⟨hKLeT, by show Real.exp ((K : ℝ) * η) ≤ sc.T; linarith [sc.hundred_le_T], hS.hPowLeH, hS.lamLower, hS.lambdaLe,
      hS.lowerBound4, hS.thin, hS.tauLe⟩
  have hon : g.IsBandConstant (P.toBoundedStep h η) := WeightSystem.toBoundedStep_adapted hP g le_rfl hKIntCast.ge
  have hBoundedStepLeOne : ∀ j μ, P.toBoundedStep h η j μ ≤ 1 := by
    intro j μ; unfold WeightSystem.toBoundedStep; split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨fun Q _ hQ hQUpper7 => ?_, fun Q _ hQ hQUpper7 => ?_⟩
  · have heC : sc.e ≤ (sc.T ^ constantValue)⁻¹ := by
      rw [hS.eEq]; exact inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT hce)
    have hOffsetCondition : ScaleConditions2 constantValue sc g := ⟨⟨heC, hS.hLowScale⟩, ZeroEstimates.WideScale.wide_scale_parameters_antitone hW hAuxLeC⟩
    have hOffsetPowLeG : (g.β * sc.T) ^ constantValue ≤ sc.G := (pow_le_pow_right₀ hOneLeHT hAuxLeC).trans hS.scaleCondition
    have hExpKEtaLeTwiceGap : Real.exp ((K : ℝ) * g.η) ≤ ((2 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
      have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T
      show Real.exp ((K : ℝ) * η) ≤ ((2 : ℕ) : ℝ) * (1 - 1 / sc.T)
      push_cast; linarith
    have hStepSupport : ∀ j μ, P.toBoundedStep h η j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + K), μ ∈ g.schemeTensor i := by
      intro j μ hStepCondition
      by_contra hno
      apply hStepCondition
      apply hon.2 j μ
      intro i hi hμ
      exact hno ⟨i, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by simp only [zero_add]; exact hi⟩, hμ⟩
    have hq : ((2 : ℕ) : ℝ) ^ m * sc.T ^ constantValue ≤ Q := by
      have h1 : (2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
        (pow_le_pow_right₀ (by norm_num) hmN).trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      have h2 : sc.T ^ constantValue ≤ (h * sc.T) ^ c :=
        (pow_le_pow_left₀ hTPos.le (by nlinarith) constantValue).trans (pow_le_pow_right₀ hOneLeHT hAuxLeC)
      have h3 : (2 : ℝ) ^ m * sc.T ^ constantValue ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
        mul_le_mul h1 h2 (pow_pos hTPos _).le (pow_nonneg (by linarith) _)
      push_cast; linarith
    exact hC w sc g hOffsetCondition hOffsetPowLeG 2 Nat.prime_two (by push_cast; linarith [sc.hundred_le_T]) 0 K
      (Nat.zero_add K).le hExpKEtaLeTwiceGap (P.toBoundedStep h η) m hmN (WeightSystem.toBoundedStep_isBounded hP h η) hBoundedStepLeOne hon
      hStepSupport Q hq (hQUpper7.trans hThetaLeQuarterT)
  · have hPWithinBounds : P.withinBounds sc.n 0 (topScaleIndex η) :=
      ⟨hP.1, hP.2.1, fun j k hj => hP.2.2.1 j k (hmN.trans hj), hP.2.2.2⟩
    have hCFPowLeG : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ hOneLeHT hcF).trans hS.scaleCondition
    have hYPowMulCFPowLeQ : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q := by
      have h2 : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hOneLeHT hcF
      have h3 : sc.Y ^ sc.n * (h * sc.T) ^ cF ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
      show sc.Y ^ sc.n * (h * sc.T) ^ cF ≤ Q
      linarith
    exact hF w sc g (ZeroEstimates.WideScale.wide_scale_parameters_antitone hW hcF) hCFPowLeG hS.eEq hS.hLowScale (P.toBoundedStep h η) Q
      (WeightSystem.toBoundedStep_isBounded hPWithinBounds h η) hon hBoundedStepLeOne hYPowMulCFPowLeQ hQUpper7

end ZetaTheory.DefectVanishesOn.HalfThresholdStage.TopScaleProfileExistence
