/- Reading edition
Derives wide scale parameters and top index bounds, then obtains vanishing weights and
admissible approximants under separate modulus size conditions.
-/

module

public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.B.BandApproximantsToVanishingWeights
public import P.Zeta.B.BoundedStepLogarithmicBands
public import P.Zeta.P.PrimeWindowBandApproximation
public import P.Zeta.S.ShiftedProfileStageDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.DefectVanishesOn.HalfThresholdStage.FifthWeights
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.MatrixExpBound

theorem wideScale_and_beta_pow_le {ce c : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} (hS : ZetaTheory.ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) {k₁ : ℤ} (hk : 0 ≤ k₁)
    (hOneLe29 : Real.exp (k₁ * η) ≤ sc.T) (hK : (k₁ : ℝ) ≤ sc.T) {c' : ℕ} (hc : 2 * c' + 2 ≤ c) :
    GridParameters c' sc (ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 k₁) sc.T ∧
      ((ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 k₁).β * sc.T) ^ c' ≤ sc.G := by
  have hOneLeT5 : 1 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : 0 < sc.T := by linarith
  have hKc : (((k₁ - 0).toNat : ℕ) : ℝ) = (k₁ : ℝ) := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    rw [sub_zero] at h1 ⊢
    exact_mod_cast h1
  have hβ : (ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 k₁).β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have hOneLeH6 : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT5) hS.hPowLeH
  have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH6 hOneLeT5
  have hcc : c' ≤ c := by omega
  have hPowLeC : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hOneLeHT hcc
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hS.lowerBound4, ?_, hS.tauLe⟩, ?_⟩
  · show (((k₁ - 0).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKc]
    exact hK
  · show Real.exp ((((k₁ - 0).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKc]
    exact hOneLe29
  · rw [hβ]
    exact (pow_le_pow_right₀ hOneLeT5 hcc).trans hS.hPowLeH
  · rw [hβ]
    exact hPowLeC.trans hS.lamLower
  · rw [hβ]
    exact hPowLeC.trans hS.lambdaLe
  · intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 hcc)
    gcongr
  · rw [hβ]
    exact hPowLeC.trans hS.scaleCondition

theorem topScaleIndex_bounds {sc : InfiniteDepthScaling} {η : ℝ} (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) (hInvEtaLeTSubOne : η⁻¹ ≤ sc.T - 1) :
    0 ≤ topScaleIndex η ∧ ((topScaleIndex η : ℤ) : ℝ) ≤ sc.T ∧ Real.exp ((topScaleIndex η : ℝ) * η) ≤ 5 * (1 - 1 / sc.T) ∧
      Real.exp ((topScaleIndex η : ℝ) * η) ≤ sc.T := by
  have hT := sc.hundred_le_T
  have hl : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have hLogLtLogTwo : Real.log 1.8 < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlt := Real.log_two_lt_d9
  have hgt := Real.log_two_gt_d9
  have hc := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have hc0 : (0 : ℝ) ≤ Real.log 1.8 / η := div_nonneg hl.le hη.le
  have hw : (topScaleIndex η : ℝ) < Real.log 1.8 / η + 1 := hc
  have hw0 : 0 ≤ topScaleIndex η := by
    unfold topScaleIndex
    exact Int.ceil_nonneg hc0
  have hLogDivLeInv : Real.log 1.8 / η ≤ η⁻¹ := by
    rw [div_eq_mul_inv]
    have : Real.log 1.8 ≤ 1 := by linarith
    nlinarith [inv_pos.2 hη]
  have hStepMulLe : (topScaleIndex η : ℝ) * η ≤ Real.log 1.8 + 1 / 50 := by
    have e1 : (topScaleIndex η : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right hw.le hη.le
    have e2 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have hExpLe : Real.exp ((topScaleIndex η : ℝ) * η) ≤ 1.8 * 2 := by
    calc Real.exp ((topScaleIndex η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log 2) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1.8 * 2 := by
          rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  have hinv : 1 / sc.T ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine ⟨hw0, by linarith, by linarith, by linarith⟩

theorem weights_and_approximant_of_topScale (hH : BandApproximantExists) : ∃ ceThreshold2 : ℕ, ∀ ce : ℕ, ceThreshold2 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) (P : WeightSystem),
    ZetaTheory.ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → 0 < η → η ≤ 1 / 50 → η⁻¹ ≤ sc.T - 1 → m ≤ sc.n → P.withinBounds m 0 (topScaleIndex η) →
    (∀ (Q : ℕ) [NeZero Q], sc.Y ^ sc.n * (h * sc.T) ^ c ≤ Q → Real.log Q ≤ sc.T →
        Nonempty (w.VanishingWeights sc Q (P.toBoundedStep h η))) ∧
      ∀ (q : ℕ) [NeZero q], (5 : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ : ZetaTheory.CellStableFamily w sc q (P.toBoundedStep h η), ZetaTheory.PrimePowerApproximation.CellApproximationBounds ζ := by
  obtain ⟨ceThreshold2, hC⟩ := ZetaTheory.SelectedCoordinatePairs.exists_good_prime_window_approx hH
  refine ⟨ceThreshold2, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.vanishing_weights_of_band_approximants hH ce
  refine ⟨2 * (cF + ceThreshold2) + 2, fun c hc => ?_⟩
  intro B x w sc h η m P hS hη eta_le_one_div_fifty hInvEtaLeTSubOne hm hP
  have hOneLeT5 : 1 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : 0 < sc.T := by linarith
  have hh : 0 < h := lt_of_lt_of_le (pow_pos hTPos4 c) hS.hPowLeH
  have hOneLeH6 : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT5) hS.hPowLeH
  have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH6 hOneLeT5
  obtain ⟨hw0, hTEstimate, hWAux, hWBound⟩ := topScaleIndex_bounds (sc := sc) hη eta_le_one_div_fifty hInvEtaLeTSubOne
  obtain ⟨approxData, hApproxSpec⟩ := wideScale_and_beta_pow_le hS hh hη eta_le_one_div_fifty hw0 hWBound hTEstimate (c' := cF) (by omega)
  obtain ⟨approxDataAlt, hApproxSpecAlt⟩ := wideScale_and_beta_pow_le hS hh hη eta_le_one_div_fifty hw0 hWBound hTEstimate (c' := ceThreshold2) (by omega)
  have hβ : (ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (topScaleIndex η)).β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have hτ : (ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (topScaleIndex η)).β⁻¹ ≤ sc.τ := by
    rw [hβ]
    exact hS.hLowScale
  obtain ⟨hst, hLeOne, hOn, hJoin⟩ := ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.bounded_step_band_properties P hP hh hη eta_le_one_div_fifty
  have hBoundedStep : IsDecreasingProfile sc.n (P.toBoundedStep h η) :=
    ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  refine ⟨fun Q _ hQ hQSpec => ?_, fun q _ hq hlq => ?_⟩
  · refine hF w sc _ approxData hApproxSpec hS.eEq hτ (P.toBoundedStep h η) Q hBoundedStep hOn hLeOne ?_ hQSpec
    rw [hβ]
    refine le_trans ?_ hQ
    have : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hOneLeHT (by omega)
    have hY : 0 ≤ sc.Y ^ sc.n := by
      have := hS.tauLe
      obtain ⟨memberS, hPBound⟩ :=
        Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
      have hLoLeY : sc.lo ≤ sc.Y := ((sc.bounded2 memberS hPBound).1).trans (sc.bounded2 memberS hPBound).2
      have hLoNonneg : 0 ≤ sc.lo := le_trans (by positivity) hS.lamLower
      exact pow_nonneg (hLoNonneg.trans hLoLeY) _
    exact mul_le_mul_of_nonneg_left this hY
  · refine hC w sc _ ⟨⟨?_, hτ⟩, approxDataAlt⟩ hApproxSpecAlt 5 Nat.prime_five (by push_cast; linarith [sc.hundred_le_T]) 0
      (ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (topScaleIndex η)).K (by simp) ?_ (P.toBoundedStep h η) m hm hst hLeOne hOn hJoin q
      ?_ (by linarith)
    · rw [hS.eEq]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 hce)
    · show Real.exp ((((topScaleIndex η - 0).toNat : ℕ) : ℝ) * η) ≤ _
      have hKc : (((topScaleIndex η - 0).toNat : ℕ) : ℝ) = (topScaleIndex η : ℝ) := by
        have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hw0)
        rw [sub_zero] at h1 ⊢
        exact_mod_cast h1
      rw [hKc]
      push_cast
      exact hWAux
    · refine le_trans ?_ hq
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 (by omega)) (by positivity)

end ZetaTheory.DefectVanishesOn.HalfThresholdStage.FifthWeights
