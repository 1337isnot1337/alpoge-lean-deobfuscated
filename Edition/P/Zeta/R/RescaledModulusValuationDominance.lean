/- Reading edition
Combines profile transformation identities and error estimates to establish valuation
dominance for the rescaled modulus change up to U − Cr − c log T.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.R.RescaledModulusChangeStage
public import P.Zeta.R.RescaledExcessProfileIdentities
public import P.Zeta.C.ConcentratedProfileSupportBounds
public import P.Zeta.C.CappedProfileValuationTransfer
public import P.Zeta.V.ValuationDominationOperations
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.T.TopScaleGridApproximationCriteria
public import P.Zeta.G.GridProfileCapAndExcess

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.RescaledModulusStage.FifthWeights

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

theorem within_bounds_map_of_monotone {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (hErrorNonneg19 : f 0 = 0) (hf1 : ∀ z, z ≤ 1 → f z ≤ 1) : WeightSystem.withinBounds (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨hanti, hle, hZero, hsupp⟩ := hP
  refine ⟨fun k i j hij => hf (hanti k hij), fun j k => hf1 _ (hle j k),
    fun j k hj => by simp only [hZero j k hj, hErrorNonneg19], fun j k hSupportPremise => hsupp j k ?_⟩
  intro h0
  apply hSupportPremise
  simp only [h0, hErrorNonneg19]

theorem toBoundedStep_map (P : WeightSystem) (f : ℝ≥0 → ℝ≥0) (hErrorNonneg19 : f 0 = 0) (h η : ℝ) :
    WeightSystem.toBoundedStep (fun j k => f (P j k)) h η = fun j μ => f (P.toBoundedStep h η j μ) := by
  funext j μ
  unfold WeightSystem.toBoundedStep
  split_ifs <;> simp [hErrorNonneg19]

theorem million_mul_log_le_self {S : ℝ} (hS : (10 : ℝ) ^ 20 ≤ S) : 1000000 * Real.log S ≤ S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ht := Real.sqrt_nonneg S
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have hSqrtSLower : (10000000000 : ℝ) ≤ Real.sqrt S := by
    have := Real.sqrt_le_sqrt hS
    rwa [show ((10 : ℝ) ^ 20) = (10000000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hLogSSqrt : Real.log S = 2 * Real.log (Real.sqrt S) := by
    rw [Real.log_sqrt hS0.le]; ring
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) hSqrtSLower)
  have hm : (10000000000 : ℝ) * Real.sqrt S ≤ Real.sqrt S * Real.sqrt S :=
    mul_le_mul_of_nonneg_right hSqrtSLower ht
  linarith

theorem half_mul_le_one_of_le_two {z : ℝ≥0} (hz : z ≤ 2) : (1 / 2 : ℝ≥0) * z ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem weighted_low_digit_sum_le {sc : InfiniteDepthScaling} (hOneLeT5 : 1 ≤ sc.T) (hS : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    10 * PrimePowerApproximation.lowDigitSum sc 4 + 11 * PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
  have hTPos4 : 0 < sc.T := by linarith
  have hLowDigitOneLeFour : PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hLowDigitFourEq : PrimePowerApproximation.lowDigitSum sc 4 = PrimePowerApproximation.lowDigitSum sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_neg hTPos4.le, ← Real.rpow_add hTPos4]
    norm_num
  have hE : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (242 / 19683 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hpos : 0 < sc.T ^ (242 / 19683 : ℝ) := Real.rpow_pos_of_pos hTPos4 _
  have hinv : 21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  have hLowDigitNineNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_nonneg hTPos4.le _
  have h21 : 21 * PrimePowerApproximation.lowDigitSum sc 4 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    rw [hLowDigitFourEq]
    calc 21 * (PrimePowerApproximation.lowDigitSum sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹)
        = PrimePowerApproximation.lowDigitSum sc 9 * (21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹) := by ring
      _ ≤ PrimePowerApproximation.lowDigitSum sc 9 * 1 := mul_le_mul_of_nonneg_left hinv hLowDigitNineNonneg
      _ = PrimePowerApproximation.lowDigitSum sc 9 := mul_one _
  linarith

end ZetaTheory.DefectVanishesOn.RescaledModulusStage.FifthWeights

namespace ZetaTheory.DefectVanishesOn.RescaledModulusStage

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem dominatesValuation_of_stage (hH : BandApproximantExists) : ∃ (threshold3 : ℕ) (C : ℝ), ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ Condition const2 em →
    ∀ Y : ProfileComparisonData w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2))
      (fun α => auxiliaryBandProfile r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2 em,
    PrimePowerApproximation.UniformStackApproximation sc (fun α => (taperedBlockWeight r (g α.1) α.2).toBoundedStep h η) (rescaledModulusChange q₁ Y.y) (3 * sc.n * Real.log sc.Y)
      (U - C * r - c * Real.log sc.T) (10 * δ + PrimePowerApproximation.lowDigitSum sc 9) := by
  obtain ⟨threshold, hC⟩ := HalfThresholdStage.FifthWeights.weights_and_approximant_of_topScale hH
  refine ⟨max threshold 20, 0, fun ce hce => ?_⟩
  have hThresholdLeCe : threshold ≤ ce := le_trans (le_max_left _ _) hce
  have hTwentyLeCe : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨c₁, hc₁⟩ := hC ce hThresholdLeCe
  refine ⟨c₁ + 10000, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ Condition const2 em H Y
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowLeT : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta (by omega)) H.step.pow_le
  have hThetaTenLeRoot : Θ ^ 10 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : ((Θ ^ 10) ^ 1000) ^ ((1000 : ℕ) : ℝ)⁻¹ = Θ ^ 10 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have e2 : (Θ ^ 10) ^ 1000 = Θ ^ 10000 := by rw [← pow_mul]
    rw [e2] at e1
    rw [← e1, show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) hThetaPowLeT (by positivity)
  have hTenPowLeRoot : (10 : ℝ) ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have e : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have hRootEstimate := FifthWeights.million_mul_log_le_self hTenPowLeRoot
  have hLogTRoot : Real.log sc.T = 1000 * Real.log (sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.log_rpow hTPos4]; ring
  have hHundredLeThetaNine : (100 : ℝ) ≤ Θ ^ 9 := le_trans hΘ (le_self_pow₀ hOneLeTheta (by norm_num))
  have hHundredThetaLeRoot : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e : Θ ^ 10 = Θ ^ 9 * Θ := by ring
    have := mul_le_mul_of_nonneg_right hHundredLeThetaNine (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hST : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hScaleConditions : PrimePowerApproximation.isAdmissible2 sc := by
    refine ⟨?_, by linarith [H.step.hSymm], ?_⟩
    · have h1 : (100 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
      have h2 : (100 : ℝ) ^ 2500 ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (10 : ℝ) ^ 5000 = 100 ^ 2500 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := h3
        _ ≤ 100 ^ c := h2
        _ ≤ Θ ^ c := h1
        _ ≤ sc.T := H.step.pow_le
    · rw [H.scale9.eEq, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hTPos4.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 hTwentyLeCe)
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.step.names]
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.hULe6]
  have hθ : (1 / 10 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have hTInvLeTenth : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hHundredLeT
    have e : ((1 / 10 : ℝ≥0) : ℝ) = 1 / 10 := by push_cast; ring
    rw [e]; linarith
  have hsupp := BlockApproximation.support_lt_top_scale_index H.etaPos H.depth
  have hFamilyWithinBounds : ∀ α : σ₀ × Fin (r + 1), (profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).withinBounds m 0 (topScaleIndex η) :=
    fun α => HalfThresholdStage.FifthWeights.excess_withinBounds (BlockApproximation.layer_profile_within_bounds H.hOneLeR2 (H.depth.1 α.1) (hsupp α.1) α.2) _
  have hp : ∀ (α : σ₀ × Fin (r + 1)) j μ, (profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η j μ ≤ 1 := fun α j μ => by
    unfold WeightSystem.toBoundedStep
    split_ifs
    exacts [(hFamilyWithinBounds α).2.1 _ _, zero_le_one]
  have hq4 : (q₁ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 (by norm_num)) (Nat.cast_nonneg _)) H.qBound2
  have hLogSumLeU : Real.log q + 30 * Real.log sc.T ≤ U := by linarith [H.qCondition, H.hULower8]
  have hLeMulTPow : ∀ z : ℝ, 0 ≤ z → z ≤ z * sc.T ^ 10 := fun z hz => le_mul_of_one_le_right hz (one_le_pow₀ hOneLeT5)
  have c1 : (q₁ : ℝ) ≤ q := (hLeMulTPow _ (Nat.cast_nonneg _)).trans H.qBound2
  have hη : 0 < η := H.etaPos
  have hEtaLeOneOverFifty : η ≤ 1 / 50 := by linarith [H.etaLe]
  have hInvEtaLeTSubOne : η⁻¹ ≤ sc.T - 1 := by linarith [H.step.eta]
  have hmn : m ≤ sc.n := by exact_mod_cast H.mLeN
  have hMonotoneMapEstimate : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (gg : ℕ → ℝ → ℝ≥0) (α : σ₀ × Fin (r + 1)),
      (∀ j μ, gg j μ = f ((profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ U + 30 * Real.log sc.T →
      Nonempty (w.VanishingWeights sc Q gg) := by
    intro f hf hErrorNonneg19 hf1 gg α hg Q _ hQ hQBounds
    have hGgEq : gg = fun j μ => f ((profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η j μ) :=
      funext fun j => funext fun μ => hg j μ
    subst hGgEq
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2) j k))
      H.scale9 hη hEtaLeOneOverFifty hInvEtaLeTSubOne hmn (FifthWeights.within_bounds_map_of_monotone (hFamilyWithinBounds α) f hf hErrorNonneg19 hf1)).1 Q ?_ (by linarith)
    · rwa [FifthWeights.toBoundedStep_map _ _ hErrorNonneg19] at key
    · calc sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ := H.qOneLower
        _ ≤ q := c1
        _ ≤ q * sc.T ^ 10 := hLeMulTPow _ (Nat.cast_nonneg _)
        _ ≤ Q := hQ
  have hex : ∀ (Q : σ₀ × Fin (r + 1) → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) ((profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η)) ∧
        Nonempty (w.VanishingWeights sc (Q α)
          (fun j μ => min ((profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η j μ) (1 / 10))) ∧
        Nonempty (w.VanishingWeights sc (Q α)
          (fun j μ => (profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η j μ - 1 / 10)) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η)) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • ((profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η +
          fun j μ => min ((profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η j μ) (1 / 10)))) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • ((profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η +
          fun j μ => (profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η j μ - 1 / 10))) := by
    intro Q _ hQ hQBounds α
    have hQAlpha := hQ α
    have hLogQAlpha := (hQBounds α).2
    refine ⟨hMonotoneMapEstimate (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) hQAlpha hLogQAlpha,
      hMonotoneMapEstimate (fun z => min z (1 / 10)) (fun _ _ hAB2 => min_le_min_right _ hAB2) (min_eq_left (by positivity))
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) hQAlpha hLogQAlpha,
      hMonotoneMapEstimate (fun z => z - 1 / 10) (fun _ _ hAB2 => tsub_le_tsub_right hAB2 _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) hQAlpha hLogQAlpha,
      hMonotoneMapEstimate (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ hAB2 => by dsimp only; gcongr) (mul_zero _)
        (fun z hz => FifthWeights.half_mul_le_one_of_le_two (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) hQAlpha hLogQAlpha,
      hMonotoneMapEstimate (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 10)))
        (fun _ _ hAB2 => by dsimp only; gcongr) (by simp)
        (fun z hz => FifthWeights.half_mul_le_one_of_le_two ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) hQAlpha hLogQAlpha,
      hMonotoneMapEstimate (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 10)))
        (fun _ _ hAB2 => by dsimp only; gcongr) (by simp)
        (fun z hz => FifthWeights.half_mul_le_one_of_le_two ((add_le_add hz (tsub_le_self.trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) hQAlpha hLogQAlpha⟩
  have hLoLeY : sc.lo ≤ sc.Y := by
    obtain ⟨memberS, hPBound⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
    exact ((sc.bounded2 memberS hPBound).1).trans (sc.bounded2 memberS hPBound).2
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT5) H.scale9.hPowLeH
  have hTLeHT : sc.T ≤ h * sc.T := le_mul_of_one_le_left hTPos4.le hOneLeH
  have hFiveLeY : (5 : ℝ) ≤ sc.Y := by
    have : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    linarith [H.scale9.lamLower]
  have hcell : ∀ α : σ₀ × Fin (r + 1), ∃ ζ : CellStableFamily w sc q₁
      (fun j μ => (profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η j μ - 1 / 10), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro α
    have key := (hc₁ c (by omega) B x w sc h η m (profileExcess (profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)) (1 / 10))
      H.scale9 hη hEtaLeOneOverFifty hInvEtaLeTSubOne hmn (HalfThresholdStage.FifthWeights.excess_withinBounds (hFamilyWithinBounds α) _)).2 q₁ ?_ ?_
    · rwa [HalfThresholdStage.FifthWeights.toBoundedStep_excess] at key
    · calc (5 : ℝ) ^ m * sc.T ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ hTPos4.le hTLeHT c) (pow_nonneg hTPos4.le _)
              (pow_nonneg (by linarith) _)
            exact (pow_le_pow_right₀ (by norm_num) hmn).trans (pow_le_pow_left₀ (by norm_num) hFiveLeY _)
        _ ≤ q₁ := H.qOneLower
    · have hQOneRealPos : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
      have := Real.log_le_log hQOneRealPos c1
      linarith [H.qCondition]
  have hBoundedStepEstimate := PrimePowerApproximation.dominates_valuation_change_modulus (p := fun α => (profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η)
    (θ := (1 / 10 : ℝ≥0)) (q' := fun _ : σ₀ × Fin (r + 1) => q₁)
    hScaleConditions hσ hU' hθ hTInvLeTenth hp (fun _ => hq4) (fun _ => hLogSumLeU) Y.y hex hcell Y.abv
  have hAdjustedULeRoot : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLargeQEstimate : ∀ (Q : σ₀ × Fin (r + 1) → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧
        Real.log (Q α) ≤ U - 10 * Real.log sc.T + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α)
        (fun j μ => min ((profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η j μ) (1 / 10))) := by
    intro Q _ hQ hQBounds α
    exact (hex Q hQ (fun α' => ⟨(hQBounds α').1, by linarith [(hQBounds α').2]⟩) α).2.1
  have hApproximationAux := PrimePowerApproximation.dominates_valuation_smul hScaleConditions hσ hAdjustedULeRoot 10 _ hLargeQEstimate hBoundedStepEstimate
  have hBoundedStepsEq : (fun α : σ₀ × Fin (r + 1) => (taperedBlockWeight r (g α.1) α.2).toBoundedStep h η) =
      fun α => (10 : ℝ≥0) • fun j μ => min ((profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η j μ) (1 / 10) := by
    funext α
    rw [excessProfile_eq_scaled_cap r H.hOneLeR2 (g α.1) α.2 (Fin.is_le α.2), toBoundedStep_scaled_cap]
    funext j μ
    simp [Pi.smul_apply, smul_eq_mul]
  have hy : rescaledModulusChange q₁ Y.y = StructuralData.smul 10 (changeModulus (1 / 10) (fun _ : σ₀ × Fin (r + 1) => q₁) Y.y) := rfl
  rw [hBoundedStepsEq, hy]
  refine WeightedStepFiberCompatibility.dominance_mono_upper_error ?_ ?_ hApproximationAux
  · have hTenLeCReal : (10 : ℝ) ≤ c := by exact_mod_cast (show 10 ≤ c by omega)
    have := mul_le_mul_of_nonneg_right hTenLeCReal hLogTNonneg
    linarith
  · have hb := FifthWeights.weighted_low_digit_sum_le hOneLeT5 (by linarith : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    have hTenCast : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
    rw [hTenCast]
    linarith

end ZetaTheory.DefectVanishesOn.RescaledModulusStage
