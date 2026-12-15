/- Reading edition
Transfers valuation dominance to binary dyadic layers with upper endpoint U − Θ and error
2^(h0 + 1) times the sum of δ and η.
-/

module

public import P.Zeta.S.SplitProfileApproximationData
public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.G.GoodModuliForGridIntervals
public import P.Zeta.W.WeightConditionRefinement
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.DyadicTransferBounds

theorem fractional_power_identities {T : ℝ} (hT : 1 ≤ T) :
    (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100000 : ℕ) = T ∧ T ^ (1 / 1000 : ℝ) = (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100 : ℕ) ∧
      T ^ (-(9 / 10 : ℝ)) = ((T ^ (1 / 10 ^ 5 : ℝ)) ^ (90000 : ℕ))⁻¹ := by
  have hTPos4 : 0 ≤ T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4, ← Real.rpow_neg hTPos4]; norm_num

theorem topScaleIndex_mul_eta_le_one {η : ℝ} (hη : 0 < η) (hEtaLe : η ≤ 1 / 100) : (MatrixExpBound.topScaleIndex η : ℝ) * η ≤ 1 := by
  unfold MatrixExpBound.topScaleIndex
  have h1 := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have h2 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : (⌈Real.log 1.8 / η⌉ : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right h1.le hη.le
  have h4 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
  linarith

theorem topScaleIndex_nonneg2 {η : ℝ} (hη : 0 < η) : 0 ≤ MatrixExpBound.topScaleIndex η := by
  unfold MatrixExpBound.topScaleIndex
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem dyadic_rounding_pow_ten_bounds {T : ℝ} (hT : 1 ≤ T) :
    T ^ 10 ≤ (2 : ℝ) ^ ⌈10 * Real.logb 2 T⌉₊ ∧ (2 : ℝ) ^ ⌈10 * Real.logb 2 T⌉₊ ≤ 2 * T ^ 10 ∧
      (⌈10 * Real.logb 2 T⌉₊ : ℝ) < 10 * Real.logb 2 T + 1 := by
  have hTPos4 : 0 < T := by linarith
  have hTenLogbNonneg : 0 ≤ 10 * Real.logb 2 T := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hT
    linarith
  set j := ⌈10 * Real.logb 2 T⌉₊ with hj
  have hj1 : 10 * Real.logb 2 T ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < 10 * Real.logb 2 T + 1 := Nat.ceil_lt_add_one hTenLogbNonneg
  have hTwoRpowLogb : (2 : ℝ) ^ (10 * Real.logb 2 T) = T ^ 10 := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hTPos4]
    norm_cast
  have hPowEqRpow : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
  refine ⟨?_, ?_, hj2⟩
  · rw [hPowEqRpow, ← hTwoRpowLogb]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj1
  · rw [hPowEqRpow]
    calc (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ (10 * Real.logb 2 T + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hj2.le
      _ = 2 * T ^ 10 := by rw [Real.rpow_add (by norm_num), hTwoRpowLogb, Real.rpow_one]; ring

end ZetaTheory.SieveParams.Sieve.DyadicTransferBounds

namespace ZetaTheory.SieveParams.Sieve

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.SieveParams.IntegralDifferentialLift

set_option maxHeartbeats 800000 in
theorem transfer_dominance_to_binary_layers (hH : BandApproximantExists) : ∃ threshold3 C₀ : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ}
    {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m h₀ e : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → WeightSystem} {D R o ε U : ℝ},
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (2 ^ (h₀ + 1) * Fintype.card σ) →
    (∀ α, (P α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) → m ≤ sc.n →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (e : ℝ) * Real.log 2 ≤ bound12 → 7 * sc.n ≤ e → 100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    ∀ s : HasLocalProductExpansion w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ e' : ℕ, e' ≤ e ∧ e ≤ e' + sc.n ∧
        ∃ s' : HasLocalProductExpansion w sc h η (binaryDyadicLayers h₀ P) (fun _ => 2 ^ e') (2 ^ h₀ * (D + h)) (Θ ^ 4)
            (Θ * o + sc.T ^ (-(9 / 10 : ℝ))) (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)),
          ∀ δ : ℝ, 0 ≤ δ → PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y (3 * sc.n * Real.log sc.Y) U δ →
            PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (binaryDyadicLayers h₀ P)) s'.y (3 * sc.n * Real.log sc.Y) (U - Θ)
              (2 ^ (h₀ + 1) * (δ + η)) := by
  obtain ⟨cS, hSConst⟩ := refinement_dominance_transfer
  obtain ⟨cW, wThreshold, hW⟩ := exists_good_modulus_top_window hH
  obtain ⟨cF3, hF⟩ := admissibleDefect_scale_consequences (max wThreshold (max cS 10))
  refine ⟨max cF3 cW, max wThreshold (max cS 10), fun ce hce => ?_⟩
  obtain ⟨cF, hF'⟩ := hF ce (le_trans (le_max_left _ _) hce)
  obtain ⟨wData, hW'⟩ := hW ce (le_trans (le_max_right _ _) hce)
  refine ⟨max cF (max wData cS), ?_⟩
  intro B x bound12 Θ w sc h η m h₀ e σ _ _ _ P D R o ε U hx hst hWithin hmn hStepLe hStepAux hRBound hRAux hD0 hDEstimate hoNonneg hoLeOne hε0 hEpsLeOne
    hZLe3 hLowDigitLeOne hNormStep s
  have hStateMono := hst.mono hx (le_max_left cF (max wData cS)) le_rfl le_rfl
  have hstMono := hst.mono hx ((le_max_left wData cS).trans (le_max_right cF (max wData cS)))
    (le_max_left wThreshold (max cS 10)) le_rfl
  obtain ⟨hScaleOk, heC, hTLeH, hHLeLo, hLoLeY, -, hResult, hEtaLower, hThetaPowLe, hFinalAux4⟩ := hF' hx hStateMono
  clear hF hF'
  have hTenPowFiveThousandLeT : (10 : ℝ) ^ 5000 ≤ sc.T := hScaleOk.1
  have hTenPowTwentyLeT : (10 : ℝ) ^ 20 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hTenPowFiveThousandLeT
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTenPowTwentyLeT
  clear hTenPowFiveThousandLeT
  have hTPos4 : 0 < sc.T := by linarith
  have hTenLeMax : 10 ≤ max wThreshold (max cS 10) := (le_max_right cS 10).trans (le_max_right _ _)
  have hCS : cS ≤ max wThreshold (max cS 10) := (le_max_left cS 10).trans (le_max_right _ _)
  have hTPowTenLeH : sc.T ^ 10 ≤ h := (pow_le_pow_right₀ hOneLeT hTenLeMax).trans hFinalAux4
  have hOneLeH : 1 ≤ h := (one_le_pow₀ hOneLeT).trans hTPowTenLeH
  have hhPos : 0 < h := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hst.step.ge
  have hThetaPos : 0 < Θ := by linarith
  have hEtaPos : 0 < η := hst.etaPos
  have hEtaLe : η ≤ 1 / 10000 := hst.step.scaleEta_pos_le_one
  have hM : (2 : ℝ) ^ (h₀ + 1) * Fintype.card σ ≤ Θ := by exact_mod_cast hst.step.names
  have hK : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hOneLeTwoPow : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  have haK : 2 * ((2 : ℝ) ^ h₀ * Fintype.card σ) ≤ Θ := by rw [pow_succ] at hM; linarith
  have hTwiceTwoPowLeTheta : 2 * (2 : ℝ) ^ h₀ ≤ Θ := by
    linarith [mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ 2 ^ h₀)]
  have hOneLeLogT : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) h3
  have hLogHTEq : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul hhPos.ne' hTPos4.ne'
  have hLogHNonneg : 0 ≤ Real.log h := Real.log_nonneg hOneLeH
  have hTLeY : sc.T ≤ sc.Y := hTLeH.trans (hHLeLo.trans hLoLeY)
  have hOneLeLogY : 1 ≤ Real.log sc.Y := hOneLeLogT.trans (Real.log_le_log hTPos4 hTLeY)
  have hnNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hnLogYLeTheta : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.hSymm.trans hst.hScaleBoundLeTheta
  have hnLeTheta : (sc.n : ℝ) ≤ Θ := by linarith [mul_le_mul_of_nonneg_left hOneLeLogY hnNonneg]
  have hLogHTLeTheta : Real.log (h * sc.T) ≤ Θ := hst.hT.trans hst.hScaleBoundLeTheta
  have hhZeroNonneg : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
  have hScaledLogTLeN : 100 * ((h₀ : ℝ) + 1) * Real.log sc.T ≤ sc.n :=
    (mul_le_mul_of_nonneg_left (by rw [hLogHTEq]; linarith) (by positivity)).trans hNormStep
  have hLogTLeThetaDiv : Real.log sc.T ≤ Θ / 100 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ h₀ + 1) (by linarith : (0 : ℝ) ≤ Real.log sc.T)]
  have hLogHTSqLeTwoTheta : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [Real.log_mul hhPos.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  have hLogHTSqNonneg : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hOneLeH (one_le_pow₀ hOneLeT))
  have hz : (e : ℝ) * Real.log 2 ≤ Θ := hZLe3.trans hst.hScaleBoundLeTheta
  have hn2 : 2 ≤ sc.n := hst.step.hNBound5
  have hLogTwoLower := Real.log_two_gt_d9
  have hOneLeELogTwo : 1 ≤ (e : ℝ) * Real.log 2 := by
    have : (14 : ℝ) ≤ e := by exact_mod_cast (show 14 ≤ e by omega)
    linarith [mul_le_mul this hLogTwoLower.le (by norm_num) (by positivity)]
  obtain ⟨hTPowAux, hTScaleAux, hTBoundAux⟩ := DyadicTransferBounds.fractional_power_identities hOneLeT
  set t := sc.T ^ (1 / 10 ^ 5 : ℝ) with ht
  have hThetaPowTenLet : Θ ^ 10 ≤ t := (pow_le_pow_right₀ (by linarith) hTenLeMax).trans hThetaPowLe
  have hThetaLeSmallT : Θ ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans hThetaPowTenLet
  have hThetaPowSixLet : Θ ^ 6 ≤ t := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hThetaPowTenLet
  have hTenPowTwentyLet : (10 : ℝ) ^ 20 ≤ t :=
    le_trans (by norm_num : (10 : ℝ) ^ 20 ≤ 100 ^ 10) ((pow_le_pow_left₀ (by norm_num) hΘ 10).trans hThetaPowTenLet)
  have hOneLet : (1 : ℝ) ≤ t := le_trans (by norm_num) hTenPowTwentyLet
  have htSqLeT : t ^ 2 ≤ sc.T := by rw [← hTPowAux]; exact pow_le_pow_right₀ hOneLet (by norm_num)
  have hHundredLet : (100 : ℝ) ≤ t := le_trans (by norm_num) hTenPowTwentyLet
  have htNonneg : (0 : ℝ) ≤ t := by linarith
  have htT : 100 * t ≤ sc.T := by linarith [mul_le_mul_of_nonneg_right hHundredLet htNonneg]
  have htSqLePowHundred : t ^ 2 ≤ t ^ 100 := pow_le_pow_right₀ hOneLet (by norm_num)
  have hMillionThetaLePow : 10 ^ 6 * Θ ≤ t ^ 100 := by
    linarith [mul_le_mul_of_nonneg_right (le_trans (by norm_num) hTenPowTwentyLet : (10 : ℝ) ^ 6 ≤ t) htNonneg]
  have htLePowHundred : t ≤ t ^ 100 := le_self_pow₀ hOneLet (by norm_num)
  have htHundredScaled : 100 * t ^ 100 ≤ sc.T := by
    rw [← hTPowAux]
    calc 100 * t ^ 100 ≤ t * t ^ 100 := mul_le_mul_of_nonneg_right hHundredLet (pow_nonneg htNonneg 100)
      _ = t ^ 101 := by ring
      _ ≤ t ^ 100000 := pow_le_pow_right₀ hOneLet (by norm_num)
  rw [hTScaleAux] at hStepLe hStepAux
  obtain ⟨hj1, hj2, hjAux⟩ := DyadicTransferBounds.dyadic_rounding_pow_ten_bounds hOneLeT
  set j := ⌈10 * Real.logb 2 sc.T⌉₊ with hjDef2
  have hjn : 2 * (j : ℝ) * h₀ ≤ sc.n := by
    have hlb : Real.logb 2 sc.T ≤ 1.45 * Real.log sc.T := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left hLogTwoLower.le (by linarith : (0 : ℝ) ≤ 1.45 * Real.log sc.T)]
    have hjLeLogBound : (j : ℝ) ≤ 14.5 * Real.log sc.T + 1 := by linarith
    have h2 : 2 * (j : ℝ) * h₀ ≤ 2 * (14.5 * Real.log sc.T + 1) * h₀ := by gcongr
    linarith [mul_le_mul_of_nonneg_left hOneLeLogT hhZeroNonneg, mul_nonneg hhZeroNonneg (by linarith : (0 : ℝ) ≤ Real.log sc.T)]
  have hTwoJHLeN : 2 * j * h₀ ≤ sc.n := by exact_mod_cast hjn
  have hTwoJHLeE : 2 * j * h₀ ≤ e := by omega
  have hFiveNLogLe : 5 * (sc.n : ℝ) * Real.log 2 ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) := by
    have h5 : 5 * sc.n ≤ e - 2 * j * h₀ := by omega
    have hFiveNLeExp : 5 * (sc.n : ℝ) ≤ ((e - 2 * j * h₀ : ℕ) : ℝ) := by exact_mod_cast h5
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith [mul_le_mul_of_nonneg_right hFiveNLeExp (by linarith : (0 : ℝ) ≤ Real.log 2)]
  have hLowDigitNineNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hFiveLeThetaPow : (5 : ℝ) ≤ Θ ^ (max wThreshold (max cS 10)) :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have hFiveDigitSumLeEta : 5 * PrimePowerApproximation.lowDigitSum sc 9 ≤ η := le_trans (mul_le_mul_of_nonneg_right hFiveLeThetaPow hLowDigitNineNonneg) hEtaLower
  have hOneLeDigitSum : o₁ sc ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    unfold o₁ PrimePowerApproximation.lowDigitSum; exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hcle : PrimePowerApproximation.thirdOrderTolerance sc ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    unfold PrimePowerApproximation.thirdOrderTolerance PrimePowerApproximation.lowDigitSum; exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hOOneNonneg : 0 ≤ o₁ sc := by unfold o₁ PrimePowerApproximation.lowDigitSum; positivity
  have hc0 : 0 ≤ PrimePowerApproximation.thirdOrderTolerance sc := by unfold PrimePowerApproximation.thirdOrderTolerance PrimePowerApproximation.lowDigitSum; positivity
  have hEntropyLeThetaSq : (2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2) ≤ Θ ^ 2 := by
    linarith [mul_le_mul (by linarith : (2 : ℝ) ^ h₀ * Fintype.card σ ≤ Θ) hz (by linarith) hThetaPos.le]
  have hsq : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) ≤ Θ := by
    calc Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) ≤ Real.sqrt (Θ ^ 2) :=
          Real.sqrt_le_sqrt hEntropyLeThetaSq
      _ = Θ := Real.sqrt_sq hThetaPos.le
  have hSqrtNonneg := Real.sqrt_nonneg ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2))
  have hSqrtEntropyLogBound : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T ≤ Θ ^ 2 / 100 := by
    linarith [mul_le_mul hsq hLogTLeThetaDiv (by linarith) hThetaPos.le]
  have hTInvLeOne : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeT
  have hTInvNonneg : 0 ≤ sc.T⁻¹ := inv_nonneg.2 hTPos4.le
  have hrange : (2 : ℝ) ^ h₀ * (R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) *
      Real.log sc.T + sc.T⁻¹) ≤ 26 * Θ ^ 3 := by
    have hBounds2 : R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T +
        sc.T⁻¹ ≤ 52 * Θ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ Θ) hThetaPos.le]
    have hNonneg39 : 0 ≤ R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) *
        Real.log sc.T + sc.T⁻¹ := by positivity
    linarith [mul_le_mul hTwiceTwoPowLeTheta hBounds2 hNonneg39 (by linarith)]
  have hUPlusLogLe : U + 30 * Real.log sc.T ≤ sc.T / 4 := by linarith [pow_nonneg htNonneg 100]
  obtain ⟨hSup, hWBound⟩ := hW' (w := w) (U := U + 30 * Real.log sc.T) hx hstMono hmn hUPlusLogLe
  have hCSLogLeTheta : (cS : ℝ) * Real.log sc.T ≤ Θ := by
    have h1 : (cS : ℝ) ≤ (max cF (max wData cS) : ℕ) := by
      exact_mod_cast (le_max_right wData cS).trans (le_max_right _ _)
    have h2 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [hLogHTEq]; linarith
    have h3 := hst.hLogHTLeN
    linarith [mul_le_mul h1 h2 (by linarith) (Nat.cast_nonneg _)]
  have hThetaCubeScaled : 10 ^ 5 * Θ ^ 3 ≤ Θ ^ 6 := by
    have h3 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
    linarith [mul_le_mul_of_nonneg_right h3 (pow_nonneg hThetaPos.le 3), pow_nonneg hThetaPos.le 3]
  have hTheta3LeTheta6 : 26 * Θ ^ 3 ≤ Θ ^ 6 := by linarith [pow_nonneg hThetaPos.le 3]
  have hThetaSqLeSmallT : Θ ^ 2 ≤ t := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hThetaPowSixLet
  have hThetaLeT : Θ ≤ sc.T := by linarith
  have hT8LeT12 : 2 * 10 ^ 14 * sc.T ^ 8 ≤ sc.T ^ 12 := by
    have h5 : 2 * 10 ^ 14 ≤ sc.T ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hTenPowTwentyLeT 4)
    linarith [mul_le_mul_of_nonneg_right h5 (pow_nonneg hTPos4.le 8)]
  have hTSqMulPowLe : sc.T ^ 2 * sc.T ^ 10 ≤ sc.T ^ 2 * h := mul_le_mul_of_nonneg_left hTPowTenLeH (by positivity)
  have hT12LeHT2 : sc.T ^ 12 ≤ h * sc.T ^ 2 := by linarith
  have hTPowEightEq : sc.T * sc.T ^ 7 = sc.T ^ 8 := by ring
  have hLogHTSqLe : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by linarith
  have hT6LogLe : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ 2 * sc.T ^ 7 := by
    linarith [mul_le_mul_of_nonneg_left hLogHTSqLe (pow_nonneg hTPos4.le 6)]
  have htLeTSq : 10 ^ 11 * t ≤ sc.T ^ 2 := by linarith [mul_le_mul_of_nonneg_right hTenPowTwentyLeT hTPos4.le]
  have hScaledTPowLeHTSq : 10 ^ 13 * sc.T ^ 8 ≤ h * sc.T ^ 2 := by linarith [pow_nonneg hTPos4.le 8]
  have hInvPowEq : (t ^ 90000)⁻¹ = t ^ 10000 * sc.T⁻¹ := by
    rw [← hTPowAux]
    field_simp
  have hSeventyThetaLe : 70 * Θ ≤ t ^ 10000 := by
    have : t ^ 2 ≤ t ^ 10000 := pow_le_pow_right₀ hOneLet (by norm_num)
    linarith [mul_le_mul_of_nonneg_right (by linarith : (70 : ℝ) ≤ t) htNonneg]
  have hSixThetaLeU : 6 * Θ ≤ U := by linarith
  have hSlApplied := hSConst (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0) (k₁ := MatrixExpBound.topScaleIndex η)
    (lo := 3 * sc.n * Real.log sc.Y) (U := U) (zc := 5 * sc.n * Real.log 2) (z := e * Real.log 2)
    (P := P) (D := D) (R := R) (o := o) (ε := ε) (S := h * sc.T ^ 2) (S₁ := sc.T) (deltaR := sc.T⁻¹) e j h₀
    hScaleOk (heC.trans (inv_anti₀ (pow_pos hTPos4 _) (pow_le_pow_right₀ hOneLeT hCS))) hSup hWithin hhPos hEtaPos
    (DyadicTransferBounds.topScaleIndex_nonneg2 hEtaPos) hFiveNLogLe le_rfl hOneLeELogTwo
    (by rw [hTScaleAux]; linarith [mul_le_mul hM hz (by linarith) hThetaPos.le])
    hResult
    (by linarith [mul_le_mul hM hz (by linarith) hThetaPos.le])
    (by
      have hBounds2 : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T + 1 ≤ Θ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hΘ hThetaPos.le]
      have hNonneg39 : 0 ≤ Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T + 1 := by
        positivity
      linarith [mul_le_mul hTwiceTwoPowLeTheta (mul_le_mul_of_nonneg_left hBounds2 (by norm_num : (0 : ℝ) ≤ 10 ^ 5))
                (by positivity) (by linarith)])
    (by linarith [mul_le_mul_of_nonneg_right hOneLeT (pow_nonneg hTPos4.le 7), pow_nonneg hTPos4.le 7])
    (by linarith [mul_le_mul hTwiceTwoPowLeTheta hRAux hRBound (by linarith)])
    (by
      have hA : D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h * Θ + 100 * sc.T ^ 7 := by linarith
      have hDPlusNonneg : 0 ≤ D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) := by positivity
      have hB1 := mul_le_mul_of_nonneg_left hThetaSqLeSmallT hhPos.le
      have hMulLe := mul_le_mul_of_nonneg_left htLeTSq hhPos.le
      have hThetaT7LeT8 : Θ * sc.T ^ 7 ≤ sc.T ^ 8 := by linarith [mul_le_mul_of_nonneg_right hThetaLeT (pow_nonneg hTPos4.le 7)]
      linarith [mul_le_mul hTwiceTwoPowLeTheta hA hDPlusNonneg (by linarith)])
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 60 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    (by rw [hTScaleAux]; linarith [pow_nonneg htNonneg 100])
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 5 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    hWBound Fintype.card_pos
    (by rw [hTScaleAux]; linarith)
    (by linarith)
    hj1 hj2 hTwoJHLeE
  obtain ⟨s0, hs0⟩ := hSlApplied s
  have hHundredLeT3 : (100 : ℝ) ≤ sc.T ^ 3 := le_trans (by linarith) (le_self_pow₀ hOneLeT (by norm_num))
  have hLogTermAddLe : D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    linarith [mul_le_mul_of_nonneg_right hHundredLeT3 (pow_nonneg hTPos4.le 7)]
  obtain ⟨s1, hy⟩ := HasLocalProductExpansion.mono (D' := 2 ^ h₀ * (D + h)) (R' := Θ ^ 4) (o' := Θ * o + sc.T ^ (-(9 / 10 : ℝ)))
    (ε' := 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀))
    (mul_le_mul_of_nonneg_left hLogTermAddLe (by positivity))
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : (26 : ℝ) ≤ Θ) (pow_nonneg hThetaPos.le 3)])
    (by
      rw [hTBoundAux, hInvPowEq]
      have hTwoPowLeTheta : (2 : ℝ) ^ h₀ ≤ Θ := by linarith
      have h1 := mul_le_mul_of_nonneg_right hTwoPowLeTheta hoNonneg
      have h2 := mul_le_mul_of_nonneg_right hTwoPowLeTheta hTInvNonneg
      have h3 := mul_le_mul_of_nonneg_right hSeventyThetaLe hTInvNonneg
      linarith)
    (by
      have hLemmaApp := DyadicTransferBounds.topScaleIndex_mul_eta_le_one hEtaPos (by linarith)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
      have hMKEtaLeN : (m : ℝ) * (((MatrixExpBound.topScaleIndex η - 0 : ℤ) : ℝ) * η) ≤ sc.n := by
        push_cast
        rw [sub_zero]
        linarith [mul_le_mul_of_nonneg_left hLemmaApp hm0]
      have hSqrtLe : Real.sqrt (m * (((MatrixExpBound.topScaleIndex η - 0 : ℤ) : ℝ) * η) / 2 ^ h₀) ≤ Real.sqrt (sc.n / 2 ^ h₀) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hMKEtaLeN (by positivity))
      have hOneTermLeEta : (2 : ℝ) ^ h₀ * (4 * o₁ sc) + o₁ sc ≤ 2 ^ h₀ * η := by
        linarith [mul_le_mul_of_nonneg_right hOneLeTwoPow hOOneNonneg,
                mul_le_mul_of_nonneg_left (by linarith : 5 * o₁ sc ≤ η) (by positivity : (0 : ℝ) ≤ 2 ^ h₀)]
      linarith)
    s0
  refine ⟨e - 2 * j * h₀, Nat.sub_le _ _, by omega, s1, fun δ hδ hA => ?_⟩
  rw [hy]
  have hb1 : (1 : ℝ) ≤ 2 ^ (h₀ + 1) := one_le_pow₀ (by norm_num)
  exact dominance_mono_upper_error
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 5 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    (by linarith [mul_le_mul_of_nonneg_right hb1 hLowDigitNineNonneg,
                mul_le_mul_of_nonneg_left (by linarith : 4 * o₁ sc + PrimePowerApproximation.lowDigitSum sc 9 ≤ η) (by positivity : (0 : ℝ) ≤ 2 ^ (h₀ + 1))])
    (hs0 δ hA)

end ZetaTheory.SieveParams.Sieve
