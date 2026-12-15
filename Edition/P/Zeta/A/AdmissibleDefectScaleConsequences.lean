/- Reading edition
Derives admissibility, scale ordering, approximation conditions, and quantitative power
bounds from sufficiently strong defect hypotheses using an inverse power estimate.
-/

module
public import P.Zeta.S.SplitProfileApproximationData
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.P.PathApproximationStability
public import P.ZeroEstimates.S.ScalingParameterInequalities

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

namespace ScaleConsequences

theorem le_inv_rpow_of_pow_le {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hk : k ≠ 0) (h : a ^ k ≤ b) :
    a ≤ b ^ ((k : ℝ)⁻¹) := by
  calc a = (a ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hk).symm
    _ ≤ b ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha k) h (by positivity)

end ScaleConsequences

theorem admissibleDefect_scale_consequences : ∀ c' : ℕ, ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ}
    {M : ℕ}, 1 ≤ x → admissibleDefect ce c c' B x bound12 Θ sc h η M →
    PrimePowerApproximation.isAdmissible2 sc ∧ sc.e ≤ (sc.T ^ c')⁻¹ ∧ sc.T ≤ h * sc.T ∧ h * sc.T ≤ sc.lo ∧ sc.lo ≤ sc.Y ∧
      WeightedStepFiberCompatibility.ScaleBounds7 c' bound12 sc h η M ∧ TransferCertificate.ApproxRegime (h * sc.T ^ 2) sc.T sc.T⁻¹ ∧
      Θ ^ c' * PrimePowerApproximation.lowDigitSum sc 9 ≤ η ∧ Θ ^ c' ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) ∧ sc.T ^ c' ≤ h := by
  intro c'
  refine ⟨c' + 20, fun ce hce => ⟨1000000 * (c' + 1), ?_⟩⟩
  intro B x bound12 Θ sc h η M _hx s
  have hCLe : c' ≤ 1000000 * (c' + 1) := by omega
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := s.step.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hHundredLeW : (100 : ℝ) ≤ bound12 := s.hScaleLower5
  have hTPowLeH : sc.T ^ (1000000 * (c' + 1)) ≤ h := s.scale9.hPowLeH
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hTPowLeH
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have hTLeHT : sc.T ≤ h * sc.T := by nlinarith
  have hThetaPowLeT : ∀ m : ℕ, m ≤ 1000000 * (c' + 1) → Θ ^ m ≤ sc.T := fun m hm =>
    (pow_le_pow_right₀ hOneLeTheta hm).trans s.step.pow_le
  have hThetaLeTRoot : ∀ k : ℕ, k ≠ 0 → k ≤ 1000000 * (c' + 1) → Θ ≤ sc.T ^ ((k : ℝ)⁻¹) := fun k hk hKBound =>
    ScaleConsequences.le_inv_rpow_of_pow_le hThetaPos.le hk (hThetaPowLeT k hKBound)
  have hThetaLeThousandthRoot : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact hThetaLeTRoot 1000 (by norm_num) (by omega)
  have hEtaPos : 0 < η := s.etaPos
  have hInvThetaLeEta : Θ⁻¹ ≤ η := by
    rw [inv_le_comm₀ hThetaPos hEtaPos]
    exact s.step.eta
  have hTenPowLeT : (10 : ℝ) ^ 5000 ≤ sc.T := by
    calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
      _ = (100 : ℝ) ^ 2500 := by rw [show (10 : ℝ) ^ 2 = 100 by norm_num]
      _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) hΘ 2500
      _ ≤ sc.T := hThetaPowLeT 2500 (by omega)
  have he : ∀ k : ℕ, k ≤ ce → sc.e ≤ (sc.T ^ k)⁻¹ := fun k hk => by
    rw [s.scale9.eEq]
    exact inv_anti₀ (pow_pos hTPos k) (pow_le_pow_right₀ hOneLeT hk)
  have hScaleConditions : PrimePowerApproximation.isAdmissible2 sc := by
    refine ⟨hTenPowLeT, ?_, ?_⟩
    · calc (sc.n : ℝ) * Real.log sc.Y ≤ bound12 := s.hSymm
        _ ≤ Θ := s.hScaleBoundLeTheta
        _ ≤ _ := hThetaLeThousandthRoot
    · rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hTPos.le, Real.rpow_natCast]
      exact he 20 (by omega)
  have hHTLeLo : h * sc.T ≤ sc.lo :=
    (le_self_pow₀ hOneLeHT (by omega : 1000000 * (c' + 1) ≠ 0)).trans s.scale9.lamLower
  have hHTPowMono : (h * sc.T) ^ c' ≤ (h * sc.T) ^ (1000000 * (c' + 1)) := pow_le_pow_right₀ hOneLeHT hCLe
  have hInvTPowLe : (sc.T ^ (1000000 * (c' + 1)))⁻¹ ≤ (sc.T ^ c')⁻¹ :=
    inv_anti₀ (pow_pos hTPos c') (pow_le_pow_right₀ hOneLeT hCLe)
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
  have hEnvironment : WeightedStepFiberCompatibility.ScaleBounds7 c' bound12 sc h η M :=
    { prime_power_scale_of_bounds := hScaleConditions
      power_bound := he c' (by omega)
      hLowScale := s.scale9.hLowScale
      lamLower := hHTPowMono.trans s.scale9.lamLower
      lambdaLe := hHTPowMono.trans s.scale9.lambdaLe
      lowerBound4 := s.scale9.lowerBound4
      thin := fun P hP => by
        obtain ⟨h1, h2⟩ := s.scale9.thin P hP
        refine ⟨h1, h2.trans ?_⟩
        exact mul_le_mul_of_nonneg_left (by linarith [hInvTPowLe]) (Nat.cast_nonneg _)
      tauLe := s.scale9.tauLe
      scaleCondition := hHTPowMono.trans s.scale9.scaleCondition
      powerBound2 := (pow_le_pow_left₀ (by linarith) s.hScaleBoundLeTheta c').trans (hThetaPowLeT c' hCLe)
      threshold_le_half := (pow_le_pow_right₀ hOneLeT hCLe).trans hTPowLeH
      hMLePow := s.step.names.trans hThetaLeThousandthRoot
      etaPos := hEtaPos
      etaLe := s.etaLe
      log_square_le_of_size := (Real.log_le_log hTPos hTLeHT).trans s.hT
      nLe := (le_mul_of_one_le_left (by linarith [sc.one_le_log_Y]) hn1).trans s.hSymm
      secondUpperBound := s.hSymm
      rpowEq := by
        rw [Real.rpow_neg hTPos.le]
        have h2 : Θ ≤ sc.T ^ (1 / 2 : ℝ) := by
          rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
          exact hThetaLeTRoot 2 (by norm_num) (by omega)
        exact (inv_anti₀ hThetaPos h2).trans hInvThetaLeEta
      lambdaLower2 := (pow_le_pow_right₀ (hOneLeT.trans sc.threshold_le_half) hCLe).trans s.scale9.lambdaLower }
  have hTLeTSq : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hOneLeT (by norm_num)
  have hS1 : sc.T ≤ h * sc.T ^ 2 := hTLeTSq.trans (le_mul_of_one_le_left (by positivity) hOneLeH)
  have hTSixthLeH : sc.T ^ 6 ≤ h := (pow_le_pow_right₀ hOneLeT (by omega)).trans hTPowLeH
  have hTransferCondition : TransferCertificate.ApproxRegime (h * sc.T ^ 2) sc.T sc.T⁻¹ :=
    { hHundredLe7 := hHundredLeT.trans hS1
      hBase3 := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hTenPowLeT
      hScaleLe10 := hS1
      hPowMulLe2 := by
        calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
          _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right hTSixthLeH (by positivity)
      lo_le2 := (one_div sc.T).le
      hInvLeOne := inv_le_one_of_one_le₀ hOneLeT
      output := ⟨sc.ω, by
        calc (h * sc.T ^ 2) ^ 140 ≤ (h ^ 2 * sc.T ^ 2) ^ 140 :=
              pow_le_pow_left₀ (mul_pos (by linarith) (pow_pos hTPos 2)).le
                (mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeH (by norm_num)) (by positivity)) 140
          _ = (h * sc.T) ^ 280 := by ring
          _ ≤ (h * sc.T) ^ (1000000 * (c' + 1)) := pow_le_pow_right₀ hOneLeHT (by omega)
          _ ≤ sc.ω.Λ := s.scale9.lambdaLe⟩ }
  have hA : Θ ^ (c' + 1) ≤ sc.T ^ (((19683 : ℕ) : ℝ)⁻¹) :=
    ScaleConsequences.le_inv_rpow_of_pow_le (pow_nonneg hThetaPos.le _) (by norm_num)
      (by rw [← pow_mul]; exact hThetaPowLeT _ (by omega))
  have hThetaPowLowDigitSumLeEta : Θ ^ c' * PrimePowerApproximation.lowDigitSum sc 9 ≤ η := by
    calc Θ ^ c' * PrimePowerApproximation.lowDigitSum sc 9 = Θ ^ c' * (sc.T ^ (((19683 : ℕ) : ℝ)⁻¹))⁻¹ := by
          rw [PrimePowerApproximation.lowDigitSum, Real.rpow_neg hTPos.le, show ((1 / 3 : ℝ) ^ 9) = ((19683 : ℕ) : ℝ)⁻¹ by norm_num]
      _ ≤ Θ ^ c' * (Θ ^ (c' + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hThetaPos _) hA) (pow_nonneg hThetaPos.le _)
      _ = Θ⁻¹ := by
          rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos hThetaPos c').ne', one_mul]
      _ ≤ η := hInvThetaLeEta
  have hThetaPowLeTRoot : Θ ^ c' ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) := by
    rw [show (1 / 10 ^ 5 : ℝ) = ((100000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact ScaleConsequences.le_inv_rpow_of_pow_le (pow_nonneg hThetaPos.le _) (by norm_num)
      (by rw [← pow_mul]; exact hThetaPowLeT _ (by omega))
  exact ⟨hScaleConditions, he c' (by omega), hTLeHT, hHTLeLo, sc.lo_le_Y, hEnvironment, hTransferCondition, hThetaPowLowDigitSumLeEta, hThetaPowLeTRoot,
    (pow_le_pow_right₀ hOneLeT hCLe).trans hTPowLeH⟩

end ZetaTheory.SieveParams.Sieve
