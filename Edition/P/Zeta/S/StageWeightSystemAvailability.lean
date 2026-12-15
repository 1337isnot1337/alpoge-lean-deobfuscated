/- Reading edition
From the stage hypotheses, derives nonemptiness of weight systems at the given exponents,
logarithmic and power comparisons between the exponents and the scale, and existence of a
suitable cell approximant.
-/

module

public import P.Zeta.S.StageSetupAndItsConsequences
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GoodModuliForExponentialGridWindows

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.StageAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

open Classical

set_option maxHeartbeats 800000 in
theorem stage_weight_systems_exist (hH : BandApproximantExists) : ∀ c₀ : ℕ, ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ) (P : τ → WeightSystem)
      (E : τ → ℕ) (U : ℝ),
    StageSetup ce c Θ B x sc h η n m τ M N e P E U →
    (∀ α, Nonempty (w.VanishingWeights sc (2 ^ E α) ((P α).toBoundedStep h η))) ∧
      (∀ α, ((2 ^ E α : ℕ) : ℝ) * (h * sc.T) ^ c₀ ≤ ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) + e * Real.log 2 ≤ sc.T / 2) ∧
      (∀ α (Q : ℕ) [NeZero Q], 2 ^ (E α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (E α + 2 * sc.n) * 2 ^ E α →
        Nonempty (w.VanishingWeights sc Q ((P α).toBoundedStep h η))) ∧
      (∀ α, ((2 ^ E α : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ∧
        3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ∧
        Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ U - 10 * Real.log sc.T ∧
        Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α, Real.log ((2 ^ E α : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ 2 ^ (5 * sc.n) ∧
      (∀ α, (2 : ℝ) ^ (5 * sc.n) * (h * sc.T) ^ (2 * c₀) ≤ 2 ^ E α) ∧
      ∀ α, ∃ ζ' : CellStableFamily w sc (2 ^ (5 * sc.n)) ((P α).toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ' := by
  intro c₀
  obtain ⟨constR, hR⟩ := stage_setup_consequences c₀
  obtain ⟨constL, hL⟩ := ZetaTheory.WeightedStepFiberCompatibility.good_modulus_of_ratio_le_four hH
  refine ⟨max constR constL, fun ce hce => ?_⟩
  obtain ⟨constCR, hcR⟩ := hR ce (le_of_max_le_left hce)
  obtain ⟨cS, hCS⟩ := hL ce (le_of_max_le_right hce)
  refine ⟨max (max constCR cS) (2 * c₀ + 3000), ?_⟩
  intro c hc Θ B x w sc h η n m τ _ M N e P E U hN
  have hConstLe : constCR ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hCSLe : cS ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc0 : 2 * c₀ + 3000 ≤ c := le_trans (le_max_right _ _) hc
  have hEtaPos : 0 < η := hN.step.hEtaPos7
  have hEtaLe : η ≤ 1 / 10000 := hN.step.scaleEta_pos_le_one
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans hN.scale9.hPowLeH
  have hHPos : 0 < h := by linarith
  have hScale : PrimePowerApproximation.isAdmissible2 sc :=
    (hcR c hConstLe Θ B x w sc h η n m τ M N e P E U hHPos hEtaPos (by linarith) hN).1
  have hn := hN.n_eq
  subst hn
  have hc1 : 1 ≤ c := by omega
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hN.step.ge
  have hThetaOne : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowLeT : Θ ^ 3000 ≤ sc.T := (pow_le_pow_right₀ hThetaOne (by omega)).trans hN.step.pow_le
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ hThetaOne (by norm_num)).trans hThetaPowLeT
  have hHundredThetaLe : 100 * Θ ≤ sc.T := by nlinarith
  have hThetaCubeLe : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    calc Θ ^ 3 = ((Θ ^ 3) ^ 1000) ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ sc.T ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact hThetaPowLeT) (by positivity)
      _ = sc.T ^ (1 / 1000 : ℝ) := by norm_num
  have hThetaScaledLe : 10000 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have hLoLeY : sc.lo ≤ sc.Y := by
    obtain ⟨p0, hp0⟩ : sc.ω.S.Nonempty := by
      by_contra hNonzero
      rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
      have h1 := sc.ω.weightSum3
      rw [hNonzero, Finset.sum_empty] at h1
      norm_num at h1
    exact (sc.bounded2 p0 hp0).1.trans (sc.bounded2 p0 hp0).2
  have hTLeHT : sc.T ≤ h * sc.T := by nlinarith
  have hHTLePow : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
  have hTY : sc.T ≤ sc.Y := hTLeHT.trans (hHTLePow.trans (hN.scale9.lamLower.trans hLoLeY))
  have hYPos : 0 < sc.Y := by linarith
  have hHTPos : 0 < h * sc.T := by linarith
  have hLogTwoLower := Real.log_two_gt_d9
  have hLogTwoLt := Real.log_two_lt_d9
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hLogTLeLogHT4 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hTPos hTLeHT
  have hTBound := hN.step.hT
  have hLogFourLe : 2 * Real.log 2 ≤ Real.log sc.Y := by
    have hLogFour : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [← hLogFour]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hNNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hNBound := hN.step.hSymm
  have hNLogFourLeLogY : (sc.n : ℝ) * (2 * Real.log 2) ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left hLogFourLe hNNonneg
  have hNAux9 : (sc.n : ℝ) ≤ 2 * (sc.n * Real.log 2) := by nlinarith
  have hCLogHTLeN : (c : ℝ) * Real.log (h * sc.T) ≤ sc.n := hN.logScaleLeN
  have hCLower : ((2 * c₀ + 3000 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc0
  push_cast at hCLower
  have hCoeffLogHTLe : (2 * c₀ + 3000 : ℝ) * Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) :=
    mul_le_mul_of_nonneg_right hCLower (hLogTNonneg.trans hLogTLeLogHT4)
  have hcSLeCast : (cS : ℝ) ≤ c := by exact_mod_cast hCSLe
  have hCSLogTLeCLogHT : (cS : ℝ) * Real.log sc.T ≤ c * Real.log (h * sc.T) :=
    (mul_le_mul_of_nonneg_right hcSLeCast hLogTNonneg).trans (mul_le_mul_of_nonneg_left hLogTLeLogHT4 (by positivity))
  have hCZeroLogTLe : (c₀ : ℝ) * Real.log sc.T ≤ c₀ * Real.log (h * sc.T) :=
    mul_le_mul_of_nonneg_left hLogTLeLogHT4 (by positivity)
  have hLogTwoPow : ∀ k : ℕ, Real.log (((2 ^ k : ℕ) : ℝ)) = k * Real.log 2 := by
    intro k
    push_cast
    rw [Real.log_pow]
  have hELower : ∀ α, 3 * sc.n * Real.log sc.Y + c * Real.log (h * sc.T) ≤ E α * Real.log 2 := by
    intro α
    have h1 := Real.log_le_log (by positivity) (hN.hProductLeTwoPowE α)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hEUpper : ∀ α, (E α : ℝ) * Real.log 2 ≤ Θ := by
    intro α
    have h1 : (E α : ℝ) ≤ e := by exact_mod_cast hN.E_le_of_singletons α
    nlinarith [hN.hELogTwoLeTheta]
  have hU := hN.hULower8
  have hExpEtaBound : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right hEtaLe h3.le]
  have hLogOnePointEightPos : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have hLogOnePointEightLeSubOne : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hCeilLt : ((topScaleIndex η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [topScaleIndex]; exact Int.ceil_lt_add_one _
  have hCeilGe : Real.log 1.8 / η ≤ ((topScaleIndex η : ℤ) : ℝ) := by rw [topScaleIndex]; exact Int.le_ceil _
  have hCeilMulLe : ((topScaleIndex η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right hCeilLt hEtaPos
    have e1 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have hCeilPos : (0 : ℝ) < ((topScaleIndex η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos hLogOnePointEightPos hEtaPos) hCeilGe
  have hCeilNonneg : (0 : ℤ) ≤ topScaleIndex η := by
    have : (0 : ℤ) < topScaleIndex η := by exact_mod_cast hCeilPos
    omega
  have hExpLe : Real.exp (((topScaleIndex η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((topScaleIndex η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr hCeilMulLe
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have hCeilLe : ((topScaleIndex η : ℤ) : ℝ) ≤ Θ + 1 := by
    have h1 : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hEtaPos.le) (by linarith)
    linarith [hN.step.eta]
  have hm : m ≤ sc.n := by exact_mod_cast hN.mLeN
  have hsup := hCS c hCSLe B x w sc h η m 0 (topScaleIndex η)
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hN.scale9 hScale hEtaPos (by linarith) hCeilNonneg
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hN.scale9.hLowScale)
    (hExpLe.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm le_rfl le_rfl
  have hlo : ∀ α, ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ E α * Real.log 2 := by
    intro α
    have h1 := hELower α
    have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hN.step.hNBound5
    have h2 : ((sc.n : ℝ) + 2) * Real.log sc.Y ≤ 3 * sc.n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hLogFiveLeThreeLogTwo : Real.log 5 ≤ 3 * Real.log 2 := by
    have hLogEightEq : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [← hLogEightEq]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hLogFiveNonneg : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hm' : (m : ℝ) ≤ sc.n := hN.mLeN
  have hMLogFiveLe : (m : ℝ) * Real.log 5 ≤ sc.n * (3 * Real.log 2) :=
    mul_le_mul hm' hLogFiveLeThreeLogTwo hLogFiveNonneg hNNonneg
  have hLogHTNonneg5 : 0 ≤ Real.log (h * sc.T) := hLogTNonneg.trans hLogTLeLogHT4
  have hCZeroLogHTNonneg : 0 ≤ (c₀ : ℝ) * Real.log (h * sc.T) := mul_nonneg (by positivity) hLogHTNonneg5
  have hNLogTwoNonneg : 0 ≤ (sc.n : ℝ) * Real.log 2 := mul_nonneg hNNonneg (by linarith)
  have hTwoNLogTwoLeTheta : 2 * ((sc.n : ℝ) * Real.log 2) ≤ Θ := by linarith
  have hNLogFiveLe : (sc.n : ℝ) * Real.log 5 ≤ sc.n * (3 * Real.log 2) := mul_le_mul_of_nonneg_left hLogFiveLeThreeLogTwo hNNonneg
  have h2n : (h * sc.T) ^ c₀ ≤ (2 : ℝ) ^ (2 * sc.n) := by
    rw [← Real.log_le_log_iff (pow_pos hHTPos _) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hTPowLeTwoPow : sc.T ^ 10 ≤ (2 : ℝ) ^ (2 * sc.n) := by
    rw [← Real.log_le_log_iff (pow_pos hTPos _) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hLogLe2 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (((2 ^ (5 * sc.n) : ℕ) : ℝ)) := by
    rw [hLogTwoPow, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hMLogFiveLe, hCSLogTLeCLogHT, hCLogHTLeN, hNAux9]
  have hz2 : Real.log (((2 ^ (5 * sc.n) : ℕ) : ℝ)) ≤ sc.T / 4 := by
    rw [hLogTwoPow, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hTwoNLogTwoLeTheta, hHundredThetaLe, hHundredLeTheta]
  refine ⟨fun α => ?_, fun α => ?_, fun α => ?_, fun α Q _ hQMem hQProp => ?_, fun α => ⟨?_, ?_, ?_, ?_⟩,
    fun α => ?_, ?_, fun α => ?_, fun α => ?_⟩
  ·
    refine (hsup (P α) (hN.hPWithinBounds α)).1 (2 ^ E α) ?_ ?_
    · rw [hLogTwoPow]; exact hlo α
    · rw [hLogTwoPow]; linarith [hEUpper α]
  · push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left h2n (by positivity)
  · rw [hLogTwoPow]
    push_cast
    linarith [hEUpper α, hN.hELogTwoLeTheta]
  · have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hLogLe : Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ Real.log Q :=
      Real.log_le_log (by positivity) (by exact_mod_cast hQMem)
    have hhi : Real.log Q ≤ Real.log  ((2 ^ (E α + 2 * sc.n + E α) : ℕ) : ℝ) :=
      Real.log_le_log hQPos (by rw [pow_add]; exact_mod_cast hQProp)
    rw [hLogTwoPow] at hLogLe hhi
    push_cast at hLogLe hhi
    refine (hsup (P α) (hN.hPWithinBounds α)).1 Q ?_ ?_
    · linarith [hlo α]
    · linarith [hEUpper α]
  · push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hTPowLeTwoPow (by positivity)
  · rw [hLogTwoPow]; push_cast; linarith [hELower α]
  · rw [hLogTwoPow]; push_cast; linarith [hEUpper α]
  · rw [hLogTwoPow]; push_cast; linarith [hEUpper α]
  · rw [hLogTwoPow]; linarith [hEUpper α]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hNLogFiveLe, hCZeroLogTLe, hCoeffLogHTLe, hCLogHTLeN, hNAux9, hCZeroLogHTNonneg, hLogHTNonneg5]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hELower α, hNLogFourLeLogY, hCoeffLogHTLe, hCZeroLogHTNonneg, hLogHTNonneg5, hNLogTwoNonneg]
  · exact (hsup (P α) (hN.hPWithinBounds α)).2 (2 ^ (5 * sc.n)) hLogLe2 hz2

end ZetaTheory.DefectVanishesOn.StageAssembly
