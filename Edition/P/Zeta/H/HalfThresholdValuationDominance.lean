/- Reading edition
Combines profile transformation and monotonicity estimates to establish valuation
dominance for the reindexed half-threshold lift up to U − c log T.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.H.HalfThresholdLiftStage
public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.G.GridProfileCapAndExcess

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.HalfThresholdStage.FifthWeights

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

theorem within_bounds_map_of_monotone3 {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (hErrorNonneg19 : f 0 = 0) (hf1 : ∀ z, z ≤ 1 → f z ≤ 1) : WeightSystem.withinBounds (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨hanti, hle, hZero, hsupp⟩ := hP
  refine ⟨fun k i j hij => hf (hanti k hij), fun j k => hf1 _ (hle j k),
    fun j k hj => by simp only [hZero j k hj, hErrorNonneg19], fun j k hSupportPremise => hsupp j k ?_⟩
  intro h0
  apply hSupportPremise
  simp only [h0, hErrorNonneg19]

theorem to_bounded_step_map2 (P : WeightSystem) (f : ℝ≥0 → ℝ≥0) (hErrorNonneg19 : f 0 = 0) (h η : ℝ) :
    WeightSystem.toBoundedStep (fun j k => f (P j k)) h η = fun j μ => f (P.toBoundedStep h η j μ) := by
  funext j μ
  unfold WeightSystem.toBoundedStep
  split_ifs <;> simp [hErrorNonneg19]

theorem dominance_mono_upper_error {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : StructuralData w (∀ α, ZMod (q α))}
    {lo U U' δ δ' : ℝ} (h : PrimePowerApproximation.UniformStackApproximation sc p y lo U δ) (hU : U' ≤ U) (hδ : δ ≤ δ') :
    PrimePowerApproximation.UniformStackApproximation sc p y lo U' δ' := by
  unfold PrimePowerApproximation.UniformStackApproximation at h ⊢
  intro Q _ hQ hInBox J
  exact TransferCertificate.le_mono_error2 (h Q hQ (fun α => ⟨(hInBox α).1, (hInBox α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

theorem million_mul_log_le_self2 {S : ℝ} (hS : (10 : ℝ) ^ 20 ≤ S) : 1000000 * Real.log S ≤ S := by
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

theorem half_mul_le_one_of_le_two2 {z : ℝ≥0} (hz : z ≤ 2) : (1 / 2 : ℝ≥0) * z ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

end ZetaTheory.DefectVanishesOn.HalfThresholdStage.FifthWeights

namespace ZetaTheory.DefectVanishesOn.HalfThresholdStage

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem uniform_fibers_bound_of_band_approximant (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → WeightSystem)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ Condition const2 em →
    ∀ Y : ProfileComparisonData w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2 em,
    PrimePowerApproximation.UniformStackApproximation sc (Sum.elim (fun α => (cappedProfile (a α) (1 / 2)).toBoundedStep h η) fun α => (profileExcess (a α) (1 / 2)).toBoundedStep h η)
      (comap2 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
        (PrimeCoordinates.uniform_fibers_equiv _) (PrimePowerApproximation.thresholdLift (1 / 2) (fun _ : σ => q₂) Y.y))
      (3 * sc.n * Real.log sc.Y) (U - c * Real.log sc.T) (δ + PrimePowerApproximation.lowDigitSum sc 9) := by
  obtain ⟨threshold, hC⟩ := FifthWeights.weights_and_approximant_of_topScale hH
  refine ⟨max threshold 20, fun ce hce => ?_⟩
  have hThresholdLeCe : threshold ≤ ce := le_trans (le_max_left _ _) hce
  have hTwentyLeCe : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨c₁, hc₁⟩ := hC ce hThresholdLeCe
  refine ⟨c₁ + 10000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ Condition const2 em H Y
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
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
  have hRootEstimate := FifthWeights.million_mul_log_le_self2 hTenPowLeRoot
  have hLogTRoot : Real.log sc.T = 1000 * Real.log (sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.log_rpow hTPos]; ring
  have hHundredLeThetaNine : (100 : ℝ) ≤ Θ ^ 9 := le_trans hΘ (le_self_pow₀ hOneLeTheta (by norm_num))
  have hHundredThetaLeRoot : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e : Θ ^ 10 = Θ ^ 9 * Θ := by ring
    have := mul_le_mul_of_nonneg_right hHundredLeThetaNine (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hST : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le hOneLeT (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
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
    · rw [H.scale9.eEq, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hTPos.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hTwentyLeCe)
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.step.names]
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.hULe6]
  have hθ : (1 / 2 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have hTInvLeHalf : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hHundredLeT
    have e : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by push_cast; ring
    rw [e]; linarith
  have hp : ∀ α j μ, (a α).toBoundedStep h η j μ ≤ 1 := fun α j μ => by
    unfold WeightSystem.toBoundedStep
    split_ifs
    exacts [(H.hAWithin α).2.1 _ _, zero_le_one]
  have hq4 : (q₂ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by norm_num)) (Nat.cast_nonneg _)) H.hQTwoScale
  have hLogSumLeU : Real.log q + 30 * Real.log sc.T ≤ U := by linarith [H.qCondition, H.hULower8]
  have hLeMulTPow : ∀ z : ℝ, 0 ≤ z → z ≤ z * sc.T ^ 10 := fun z hz => le_mul_of_one_le_right hz (one_le_pow₀ hOneLeT)
  have hQThreeLeQOne : (q₃ : ℝ) ≤ q₁' := (hLeMulTPow _ (Nat.cast_nonneg _)).trans H.hQThreeScale
  have c2 : (q₁' : ℝ) ≤ q₂ := (hLeMulTPow _ (Nat.cast_nonneg _)).trans H.hQOnePrimeLeQTwo
  have c1 : (q₂ : ℝ) ≤ q := (hLeMulTPow _ (Nat.cast_nonneg _)).trans H.hQTwoScale
  have hh : 0 < h := lt_of_lt_of_le (pow_pos hTPos c) H.scale9.hPowLeH
  have hη : 0 < η := H.step.hEtaPos7
  have hEtaLeFiftieth : η ≤ 1 / 50 := by linarith [H.step.scaleEta_pos_le_one]
  have hInvEtaLeTSubOne : η⁻¹ ≤ sc.T - 1 := by linarith [H.step.eta]
  have hmn : m ≤ sc.n := by exact_mod_cast H.mLeN
  have hMonotoneMapEstimate : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (g : ℕ → ℝ → ℝ≥0) (α : σ), (∀ j μ, g j μ = f ((a α).toBoundedStep h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ U + 30 * Real.log sc.T →
      Nonempty (w.VanishingWeights sc Q g) := by
    intro f hf hErrorNonneg19 hf1 g α hg Q _ hQ hInBox
    have hGEq : g = fun j μ => f ((a α).toBoundedStep h η j μ) := funext fun j => funext fun μ => hg j μ
    subst hGEq
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (a α j k)) H.scale9 hη hEtaLeFiftieth hInvEtaLeTSubOne hmn
      (FifthWeights.within_bounds_map_of_monotone3 (H.hAWithin α) f hf hErrorNonneg19 hf1)).1 Q ?_ (by linarith)
    · rwa [FifthWeights.to_bounded_step_map2 _ _ hErrorNonneg19] at key
    · calc sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ := H.hQLower14
        _ ≤ q₁' := hQThreeLeQOne
        _ ≤ q₂ := c2
        _ ≤ q := c1
        _ ≤ q * sc.T ^ 10 := hLeMulTPow _ (Nat.cast_nonneg _)
        _ ≤ Q := hQ
  have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) ((a α).toBoundedStep h η)) ∧
        Nonempty (w.VanishingWeights sc (Q α) (fun j μ => min ((a α).toBoundedStep h η j μ) (1 / 2))) ∧
        Nonempty (w.VanishingWeights sc (Q α) (fun j μ => (a α).toBoundedStep h η j μ - 1 / 2)) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (a α).toBoundedStep h η)) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) •
          ((a α).toBoundedStep h η + fun j μ => min ((a α).toBoundedStep h η j μ) (1 / 2)))) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) •
          ((a α).toBoundedStep h η + fun j μ => (a α).toBoundedStep h η j μ - 1 / 2))) := by
    intro Q _ hQ hInBox α
    have hQAlpha := hQ α
    have hLogQAlpha := (hInBox α).2
    refine ⟨hMonotoneMapEstimate (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) hQAlpha hLogQAlpha,
      hMonotoneMapEstimate (fun z => min z (1 / 2)) (fun _ _ hLeArg => min_le_min_right _ hLeArg) (by simp)
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) hQAlpha hLogQAlpha,
      hMonotoneMapEstimate (fun z => z - 1 / 2) (fun _ _ hLeArg => tsub_le_tsub_right hLeArg _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) hQAlpha hLogQAlpha,
      hMonotoneMapEstimate (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ hLeArg => mul_le_mul_of_nonneg_left hLeArg (by positivity)) (mul_zero _)
        (fun z hz => FifthWeights.half_mul_le_one_of_le_two2 (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) hQAlpha hLogQAlpha,
      hMonotoneMapEstimate (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 2)))
        (fun _ _ hLeArg => mul_le_mul_of_nonneg_left (add_le_add hLeArg (min_le_min_right _ hLeArg)) (by positivity)) (by simp)
        (fun z hz => FifthWeights.half_mul_le_one_of_le_two2 ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) hQAlpha hLogQAlpha,
      hMonotoneMapEstimate (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 2)))
        (fun _ _ hLeArg => mul_le_mul_of_nonneg_left (add_le_add hLeArg (tsub_le_tsub_right hLeArg _)) (by positivity)) (by simp)
        (fun z hz => FifthWeights.half_mul_le_one_of_le_two2 ((add_le_add hz (tsub_le_self.trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) hQAlpha hLogQAlpha⟩
  have hLoLeY : sc.lo ≤ sc.Y := by
    obtain ⟨memberS, hPBound⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
    exact ((sc.bounded2 memberS hPBound).1).trans (sc.bounded2 memberS hPBound).2
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT) H.scale9.hPowLeH
  have hTLeHT : sc.T ≤ h * sc.T := le_mul_of_one_le_left hTPos.le hOneLeH
  have hFiveLeY : (5 : ℝ) ≤ sc.Y := by
    have : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    linarith [H.scale9.lamLower]
  have hcell : ∀ α, ∃ ζ : CellStableFamily w sc q₂ (fun j μ => (a α).toBoundedStep h η j μ - 1 / 2), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro α
    have key := (hc₁ c (by omega) B x w sc h η m (profileExcess (a α) (1 / 2)) H.scale9 hη hEtaLeFiftieth hInvEtaLeTSubOne hmn
      (FifthWeights.excess_withinBounds (H.hAWithin α) _)).2 q₂ ?_ ?_
    · rwa [FifthWeights.toBoundedStep_excess] at key
    · calc (5 : ℝ) ^ m * sc.T ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ hTPos.le hTLeHT c) (pow_nonneg hTPos.le _)
              (pow_nonneg (by linarith) _)
            exact (pow_le_pow_right₀ (by norm_num) hmn).trans (pow_le_pow_left₀ (by norm_num) hFiveLeY _)
        _ ≤ q₃ := H.hQLower14
        _ ≤ q₁' := hQThreeLeQOne
        _ ≤ q₂ := c2
    · have hQTwoPos3 : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
      have := Real.log_le_log hQTwoPos3 c1
      linarith [H.qCondition]
  have key := PrimePowerApproximation.dominates_thresholdLift_split (p := fun α => (a α).toBoundedStep h η) (θ := (1 / 2 : ℝ≥0)) (q' := fun _ : σ => q₂)
    hScaleConditions hσ hU' hθ hTInvLeHalf hp (fun _ => hq4) (fun _ => hLogSumLeU) Y.y hex hcell Y.abv
  simp only [FifthWeights.toBoundedStep_cap, FifthWeights.toBoundedStep_excess]
  refine FifthWeights.dominance_mono_upper_error key ?_ ?_
  · have hTenLeCReal : (10 : ℝ) ≤ c := by exact_mod_cast (show 10 ≤ c by omega)
    have := mul_le_mul_of_nonneg_right hTenLeCReal hLogTNonneg
    linarith
  · have : PrimePowerApproximation.lowDigitSum sc 4 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
      unfold PrimePowerApproximation.lowDigitSum
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    linarith

end ZetaTheory.DefectVanishesOn.HalfThresholdStage
