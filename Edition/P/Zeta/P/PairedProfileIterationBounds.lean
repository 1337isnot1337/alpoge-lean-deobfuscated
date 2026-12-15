/- Reading edition
Combines scale inequalities and a bound on the weight of a transformed profile to obtain
iteration estimates under the band approximant hypothesis.
-/

module
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.P.PairedProfileApproximantExistence
public import P.Zeta.B.BlockApproximantWithModuliData
public import P.Zeta.C.ConcentratedProfileSupportBounds
public import P.Zeta.W.WeightSplittingAndTaperedBlocks
public import P.Zeta.R.ReplicatedWeightHeightEstimate
public import P.Zeta.S.ScaleParameterMonotonicity
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

namespace PairedProfileBounds

theorem nonempty_of_weaken_bounds {w : Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] {a b : σ → WeightSystem} {θ c : ℝ≥0} {D R o ν e lo U δ δ₁ Condition const2 em : ℝ}
    (S : ProfileComparisonData w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ Condition const2 em) {D' R' o' ν' e' U' δ' spread lam2 em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (he : e ≤ e') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hδ₁ : δ₁ ≤ spread) (hΛ : const2 ≤ lam2) (hem : em ≤ em') :
    Nonempty (ProfileComparisonData w sc h η σ q q₁ a b θ c D' R' o' ν' e' lo U' δ' spread Condition lam2 em') := by
  obtain ⟨ζ, hG, hN⟩ := S.controlled_approx_of_same_point
  exact ⟨{ y := S.y
           rat := ZetaTheory.TransferCertificate.pathApprox_mono S.rat hR hD ho
           norm_le_of_boundedBy := S.norm_le_of_boundedBy.trans hν
           controlled_approx_of_same_point := ⟨ζ, hG, fun X hX => (hN X hX).trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))⟩
           abv := ZetaTheory.WeightedStepFiberCompatibility.dominance_mono_upper_error hU hδ S.abv
           upper := fun ζ₁ hζ₁ => ZetaTheory.TransferCertificate.le_mono_error2 (S.upper ζ₁ hζ₁)
             (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
           mod := ZetaTheory.TransferCertificate.asympMonotone_mono S.mod hΛ hem }⟩

theorem one_le_y3 (sc : InfiniteDepthScaling) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra hNonzero
    rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
    have h1 := sc.ω.weightSum3
    rw [hNonzero, Finset.sum_empty] at h1
    norm_num at h1
  have h7 := sc.ω.primeGe P hP
  have h1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P : ℕ))
  exact h1.trans (sc.bounded2 P hP).2

theorem low_digit_sum_mul_theta_sq_le_one {sc : InfiniteDepthScaling} {Θ : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hc : 39366 ≤ c) (hT : Θ ^ c ≤ sc.T) :
    PrimePowerApproximation.lowDigitSum sc 9 * Θ ^ 2 ≤ 1 := by
  have hTPos4 : 0 < sc.T := by linarith [sc.hundred_le_T]
  have h1 : Θ ^ 2 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 9) := by
    have hThetaSqPowLeT : (Θ ^ 2) ^ (19683 : ℕ) ≤ sc.T := by
      rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hΘ (by omega)) hT
    have h2 := Real.rpow_le_rpow (by positivity) hThetaSqPowLeT (by positivity : (0 : ℝ) ≤ ((19683 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
    convert h2 using 2; norm_num
  unfold PrimePowerApproximation.lowDigitSum
  rw [Real.rpow_neg hTPos4.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hTPos4 _)]
  linarith

theorem twice_neg_nine_tenths_le (sc : InfiniteDepthScaling) : 2 * sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(6 / 10 : ℝ)) := by
  have hTPos4 : 0 < sc.T := by linarith [sc.hundred_le_T]
  have e : sc.T ^ (-(6 / 10 : ℝ)) = sc.T ^ ((3 : ℝ) / 10) * sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_add hTPos4]; norm_num
  have hy0 : 0 ≤ sc.T ^ ((3 : ℝ) / 10) := Real.rpow_nonneg hTPos4.le _
  have hTRpowTenEqCube : (sc.T ^ ((3 : ℝ) / 10)) ^ (10 : ℕ) = sc.T ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (sc.T ^ ((3 : ℝ) / 10)) 10, ← Real.rpow_mul hTPos4.le,
      show (3 : ℝ) / 10 * ((10 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : 2 ≤ sc.T ^ ((3 : ℝ) / 10) := by
    rcases lt_or_ge (sc.T ^ ((3 : ℝ) / 10)) 2 with hlt | hSumLe23
    · have h := pow_lt_pow_left₀ hlt hy0 (by norm_num : (10 : ℕ) ≠ 0)
      rw [hTRpowTenEqCube] at h
      have hHundredCubeLeTCube : (100 : ℝ) ^ 3 ≤ sc.T ^ 3 := pow_le_pow_left₀ (by norm_num) sc.hundred_le_T 3
      norm_num at h hHundredCubeLeTCube
      linarith
    · exact hSumLe23
  rw [e]
  have hTNegNineTenthsNonneg : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg hTPos4.le _
  nlinarith

theorem rpow_pow_le_rpow_of_mul_le {Θ y z : ℝ} {k : ℕ} (hΘ : 1 ≤ Θ) (h : y * k ≤ z) : (Θ ^ y) ^ k ≤ Θ ^ z := by
  rw [← Real.rpow_mul_natCast (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hΘ h

theorem rpow_add_twenty_le_rpow {Θ a C : ℝ} (hΘ : 100 ≤ Θ) (ha : 0 ≤ a) (hC : a + 1 ≤ C) : Θ ^ a + 20 ≤ Θ ^ C := by
  have hThetaPos : 0 < Θ := by linarith
  have h1 : 1 ≤ Θ ^ a := Real.one_le_rpow (by linarith) ha
  have h2 : Θ ^ (a + 1) ≤ Θ ^ C := Real.rpow_le_rpow_of_exponent_le (by linarith) hC
  rw [Real.rpow_add_one hThetaPos.ne'] at h2
  nlinarith

theorem theta_and_sum_le_next_rpow {Θ C₅ : ℝ} (hΘ : 100 ≤ Θ) (hCFiveBound : 1 ≤ C₅) :
    Θ ≤ Θ ^ (C₅ + 1) ∧ ∀ R : ℝ, R ≤ Θ → R + Θ ^ C₅ ≤ Θ ^ (C₅ + 1) := by
  have hThetaPos : 0 < Θ := by linarith
  have hOneLeTheta8 : 1 ≤ Θ := by linarith
  have h1 : Θ ≤ Θ ^ C₅ := by simpa using Real.rpow_le_rpow_of_exponent_le hOneLeTheta8 hCFiveBound
  have e : Θ ^ (C₅ + 1) = Θ ^ C₅ * Θ := Real.rpow_add_one hThetaPos.ne' C₅
  refine ⟨?_, fun R hR => ?_⟩
  · rw [e]; nlinarith
  · rw [e]; nlinarith

theorem half_profile_weight_le_twice_m {a : WeightSystem} {η : ℝ} {m : ℕ} (ha : a.withinBounds m 0 (topScaleIndex η)) (hη : 0 < η) (hEtaLe5 : η ≤ 1 / 10000) :
    WeightSystem.wt (profileExcess a (1 / 2)) η m 0 (topScaleIndex η) ≤ 2 * m := by
  have hCeilNonneg : 0 ≤ topScaleIndex η := by
    unfold topScaleIndex; exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have h1 := wt_le_mul_exp_sub_one (profileExcess a (1 / 2)) (fun j k => tsub_le_self.trans (ha.2.1 j k)) hη.le m hCeilNonneg
  have hProductLeU : Real.exp ((topScaleIndex η : ℝ) * η) ≤ 2 := by
    have hc := Int.ceil_lt_add_one (Real.log 1.8 / η)
    have hCeilMulEtaLe : (topScaleIndex η : ℝ) * η ≤ Real.log 1.8 + η := by
      have h2 := mul_le_mul_of_nonneg_right hc.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
      unfold topScaleIndex; exact h2
    have hEtaLeLogRatio : η ≤ Real.log (10 / 9) := by
      have h3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
      norm_num at h3
      linarith
    calc Real.exp ((topScaleIndex η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log (10 / 9)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 2 := by rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]; norm_num
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc WeightSystem.wt (profileExcess a (1 / 2)) η m 0 (topScaleIndex η) ≤ m * (Real.exp ((topScaleIndex η : ℝ) * η) - 1) := h1
    _ ≤ m * (2 - 1) := mul_le_mul_of_nonneg_left (by linarith) hm0
    _ ≤ 2 * m := by linarith

end PairedProfileBounds

open PairedProfileBounds

set_option maxHeartbeats 800000 in
theorem exists_paired_profile_iteration (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (N' eq e₁ e₁' eq₂ e₃ : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ const2 em X : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → 1 ≤ x → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 → c * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / 20 →
    1 ≤ r → (m : ℝ) ≤ sc.n → (r : ℝ) ≤ sc.n → HasBandSupport η m g → Nonempty σ₀ →
    k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ Θ →
    Θ ^ (25 * C) ≤ N' → (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (2 : ℝ) ^ e₁ * sc.T ^ 10 ≤ 2 ^ eq → (2 : ℝ) ^ eq₂ * sc.T ^ 10 ≤ 2 ^ eq →
    (2 : ℝ) ^ e₁' * sc.T ^ 10 ≤ 2 ^ e₁ → (2 : ℝ) ^ e₁' * sc.T ^ 10 ≤ 2 ^ eq₂ →
    (2 : ℝ) ^ e₃ * sc.T ^ 10 ≤ 2 ^ e₁' → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ e₃ →
    eq ≤ eq₂ + sc.n → eq * Real.log 2 ≤ Θ → η ≤ (eq * Real.log 2) ^ (-3 : ℝ) →
    1 ≤ R → R ≤ Θ → 0 ≤ D → N' * (D + sc.T ^ c) ≤ h * sc.T / 2 → 0 ≤ X →
    D ≤ h * (∑ α : σ₀ × Fin (r + 1), WeightSystem.wt (weightedBandProfile r (g α.1) α.2) η m 0 (topScaleIndex η)) * (eq * Real.log 2) +
      h * Fintype.card (σ₀ × Fin (r + 1)) * X →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) / 2 → 0 ≤ e → e ≤ 1 / 4 → e * sc.n * (eq * Real.log 2) ^ 2 ≤ sc.n ^ 2 →
    0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 5 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ δ₁ → 0 ≤ em → 0 ≤ const2 → const2 + 20 ≤ sc.T ^ (1 / 100 : ℝ) →
    ProfileComparisonData w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ e₁) (fun α => weightedBandProfile r (g α.1) α.2)
      (fun α => auxiliaryBandProfile r η k₀ α.2) (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) const2 em →
    Nonempty (ProfileComparisonData w sc h η ((σ₀ × Fin N') × Fin (r + 1)) (2 ^ eq₂) (2 ^ e₃)
      (fun α => profileExcess (weightedBandProfile r (g α.1.1) α.2) (1 / 2)) (fun α => auxiliaryBandProfile r η k₀ α.2) 0 (1 / 2)
      (h * (∑ α : (σ₀ × Fin N') × Fin (r + 1), WeightSystem.wt (profileExcess (weightedBandProfile r (g α.1.1) α.2) (1 / 2)) η m 0
          (topScaleIndex η)) * (eq₂ * Real.log 2) +
        C * h * Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) * (X + sc.n ^ 2))
      (Θ ^ C * N') (Real.sqrt N' * (o + 2 * sc.T ^ (-(9 / 10 : ℝ))))
      (C * Real.sqrt ((m + 1) * Fintype.card ((σ₀ × Fin N') × Fin (r + 1))))
      (C * (e + PrimePowerApproximation.lowDigitSum sc 9)) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T)
      (C * (δ + PrimePowerApproximation.lowDigitSum sc 9)) (C * (δ₁ + em + PrimePowerApproximation.lowDigitSum sc 9)) (sc.T ^ (1 / 1000 : ℝ))
      (C * N' * (const2 + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨ceFive, C₅, hCFiveBound, h₅⟩ := exists_paired_family_approximant hH
  obtain ⟨ceSix, C₆, hCSix, h₆⟩ := exists_block_profile_approximant hH
  refine ⟨max ceFive ceSix, fun ce hce => ?_⟩
  obtain ⟨cFive, hC5Spec⟩ := h₅ ce (le_of_max_le_left hce)
  obtain ⟨c₆, hKLe7⟩ := h₆ ce (le_of_max_le_right hce)
  refine ⟨(C₅ + 1) * C₆ + 4 * C₆ + C₅ + 6, by nlinarith [mul_nonneg (show (0 : ℝ) ≤ C₅ + 1 by linarith) (show (0 : ℝ) ≤ C₆ by linarith)], fun C hC => ?_⟩
  refine ⟨cFive + c₆ + (⌈C₅⌉₊ + 1) * c₆ + 39367, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g N' eq e₁ e₁' eq₂ e₃ k₀ D R o ν e U δ δ₁ const2 em X hS hx hSt hStAux hRAux hr1
    hmn hrn hCoordinateDependence hNonzero hk₀ hProductLeU hOneLeN4 hNPrimeLeSq hOneLeQ4 hQAuxBound hq3 hq4 hPowBound9 hSixth4 heq hLogLe35 hη hR1 hEvalRZero hD0 hND hX hDLe10 hONonneg ho he0 he
    hEBound18 hDeltaLower3 hUnitNondegenerate hScaledSum4 hFirstNonneg4 hSecondNonneg4 hLambdaLower3 hΛ hUp
  haveI := hNonzero
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have hOneLeTheta8 : (1 : ℝ) ≤ Θ := by linarith only [hΘ]
  have hThetaPos : (0 : ℝ) < Θ := by linarith only [hΘ]
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith only [sc.hundred_le_T]
  have hTPos4 : (0 : ℝ) < sc.T := by linarith only [hOneLeT]
  have hThetaPowLeT : Θ ^ c ≤ sc.T := hSt.pow_le
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hS.hPowLeH
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hY : (1 : ℝ) ≤ sc.Y := one_le_y3 sc
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
  have hEtaPos : 0 < η := hSt.hEtaPos7
  have hEtaLe5 : η ≤ 1 / 10000 := hSt.scaleEta_pos_le_one
  have hCFiveLeC : cFive ≤ c := by omega
  have hCSixLeC : c₆ ≤ c := by omega
  have hTPowLe5 : sc.T ^ cFive ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT hCFiveLeC
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hLogHTNonneg : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg hOneLeHT
  have hCombinedLeC : (C₅ + 1) * C₆ + 4 * C₆ + C₅ + 6 ≤ C := hC
  have hC56Nonneg : 0 ≤ (C₅ + 1) * C₆ := mul_nonneg (by linarith only [hCFiveBound]) (by linarith only [hCSix])
  have hN1 : (1 : ℝ) ≤ N' := le_trans (Real.one_le_rpow hOneLeTheta8 (by linarith only [hCombinedLeC, hC56Nonneg, hCSix, hCFiveBound])) hOneLeN4
  have hNPrimeNonneg : (0 : ℝ) ≤ N' := by linarith only [hN1]
  have hTPowNonneg4 : 0 ≤ sc.T ^ c := pow_nonneg hTPos4.le c
  have hDLe6 : D ≤ h * sc.T := by
    have h1 : (N' : ℝ) * D ≤ N' * (D + sc.T ^ c) := mul_le_mul_of_nonneg_left (by linarith only [hTPowNonneg4]) hNPrimeNonneg
    linarith only [le_mul_of_one_le_left hD0 hN1, h1, hND, hOneLeHT]
  have hComponentCondition : ∀ α : σ₀ × Fin (r + 1), (weightedBandProfile r (g α.1) α.2).withinBounds m 0 (topScaleIndex η) := fun α =>
    layer_profile_within_bounds hr1 (fun k => hCoordinateDependence.1 α.1 k) (fun k hk => support_lt_top_scale_index hEtaPos hCoordinateDependence α.1 k hk) α.2
  have hWithinShift : ∀ α : σ₀ × Fin (r + 1), (auxiliaryBandProfile r η k₀ α.2).withinBounds r k₀ ⌈Real.log 2 / η⌉ := fun α =>
    aux_profile_within_bounds hEtaPos hr1 hk₀ α.2
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
  have h31 : (2 : ℝ) ^ e₃ ≤ 2 ^ e₁' := le_trans (le_mul_of_one_le_right (by positivity) hOneLeTPowTen) hPowBound9
  have hTwoPowLe4 : (2 : ℝ) ^ e₁' ≤ 2 ^ eq₂ := le_trans (le_mul_of_one_le_right (by positivity) hOneLeTPowTen) hq4
  have hYNonneg : (0 : ℝ) ≤ sc.Y := by linarith only [hY]
  have hYCubePowMulLeTwoPow : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₆ ≤ (2 : ℝ) ^ e₃ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeHT hCSixLeC) (pow_nonneg hYNonneg _)) hSixth4
  have hYPowMulLeTwoPow : sc.Y ^ sc.n * (h * sc.T) ^ cFive ≤ (2 : ℝ) ^ e₃ :=
    le_trans (mul_le_mul (pow_le_pow_right₀ hY (by omega)) (pow_le_pow_right₀ hOneLeHT hCFiveLeC) (pow_nonneg (by linarith only [hOneLeHT]) _)
      (pow_nonneg hYNonneg _)) hSixth4
  have hDigitSumThetaSqLeOne : PrimePowerApproximation.lowDigitSum sc 9 * Θ ^ 2 ≤ 1 := low_digit_sum_mul_theta_sq_le_one hOneLeTheta8 (by omega) hThetaPowLeT
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := Real.rpow_nonneg hTPos4.le _
  have hFourLeThetaSq : (4 : ℝ) ≤ Θ ^ 2 := by nlinarith only [hΘ]
  have hLowDigitLe3 : PrimePowerApproximation.lowDigitSum sc 9 ≤ 1 / 4 := by nlinarith only [hDigitSumThetaSqLeOne, hFourLeThetaSq, hLowDigitSumNonneg]
  have hScaleAux := twice_neg_nine_tenths_le sc
  have hTNegNineTenthsNonneg2 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg hTPos4.le _
  have hTNegSixTenthsNonneg : 0 ≤ sc.T ^ (-(6 / 10 : ℝ)) := Real.rpow_nonneg hTPos4.le _
  have hTRootNonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos4.le _
  have hC5LogLe : (cFive : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hCFiveLeC) hLogTNonneg
  have hC5LogNonneg : 0 ≤ (cFive : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hLogTNonneg
  obtain ⟨cSix, hThetaPowAux⟩ := theta_and_sum_le_next_rpow hΘ hCFiveBound
  have hcR : (C₅ + 1) * (c₆ : ℝ) ≤ (c : ℝ) := by
    have h1 : (⌈C₅⌉₊ + 1) * c₆ ≤ c := by omega
    have h2 : ((⌈C₅⌉₊ : ℝ) + 1) * c₆ ≤ c := by exact_mod_cast h1
    have h3 : C₅ ≤ (⌈C₅⌉₊ : ℝ) := Nat.le_ceil C₅
    nlinarith only [h2, h3, (Nat.cast_nonneg c₆ : (0 : ℝ) ≤ c₆)]
  have hThetaPowCSixLe : (Θ ^ (C₅ + 1)) ^ c₆ ≤ sc.T :=
    ((rpow_pow_le_rpow_of_mul_le hOneLeTheta8 hcR).trans_eq (Real.rpow_natCast Θ c)).trans hThetaPowLeT
  have hThetaPowLeN2 : (Θ ^ (C₅ + 1)) ^ 25 ≤ (N' : ℝ) :=
    (rpow_pow_le_rpow_of_mul_le hOneLeTheta8 (show (C₅ + 1) * ((25 : ℕ) : ℝ) ≤ 25 * C by push_cast; linarith only [hCombinedLeC, hC56Nonneg, hCSix, hCFiveBound])).trans hOneLeN4
  have hThetaPowAddLe : (Θ ^ (C₅ + 1)) ^ C₆ + 20 ≤ Θ ^ C := by
    rw [← Real.rpow_mul hThetaPos.le]; exact rpow_add_twenty_le_rpow hΘ hC56Nonneg (by linarith only [hCombinedLeC, hCSix, hCFiveBound])
  have hAdmissible9 : BandScaleBounds cFive Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    ⟨hSt.ge, (pow_le_pow_right₀ hOneLeTheta8 hCFiveLeC).trans hSt.pow_le, hSt.names, hSt.eta, hSt.hSymm, hSt.hT, hSt.hEtaPos7,
      hSt.scaleEta_pos_le_one, hSt.hNBound5⟩
  have hAdmissiblePow : BandScaleBounds c₆ (Θ ^ (C₅ + 1)) sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    ⟨by linarith only [hΘ, cSix], hThetaPowCSixLe, hSt.names.trans cSix, hSt.eta.trans cSix, hSt.hSymm.trans cSix, hSt.hT.trans cSix,
      hSt.hEtaPos7, hSt.scaleEta_pos_le_one, hSt.hNBound5⟩
  obtain ⟨fiveWitness⟩ := hC5Spec Θ B x w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ e₁) (2 ^ e₁') (2 ^ eq₂) (2 ^ e₃)
    (fun α => weightedBandProfile r (g α.1) α.2) (fun α => auxiliaryBandProfile r η k₀ α.2) m r k₀ D R o ν e U δ δ₁
    (sc.T ^ (1 / 1000 : ℝ)) const2 em (ZetaTheory.SieveParams.IndexSize.scaleParameters_mono hx hCFiveLeC hS) hAdmissible9 hmn hrn hComponentCondition hWithinShift hk₀ hProductLeU
    (by exact_mod_cast hOneLeQ4) (by exact_mod_cast hQAuxBound) (by exact_mod_cast hq3) (by exact_mod_cast hq4)
    (by exact_mod_cast hPowBound9) (by exact_mod_cast hYPowMulLeTwoPow) (by push_cast; rw [Real.log_pow]; exact hLogLe35) hR1 hEvalRZero
    inferInstance hD0 hDLe6 rfl hONonneg (by linarith only [ho, hTNegSixTenthsNonneg]) hDeltaLower3 (by linarith only [hUnitNondegenerate, hTRootNonneg]) hScaledSum4 hFirstNonneg4 hSecondNonneg4
    hLambdaLower3 he0 (by linarith only [he]) (by linarith only [hΛ]) hUp
  have hNDLe : (N' : ℝ) * (D + sc.T ^ cFive) ≤ h * sc.T / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hTPowLe5]) hNPrimeNonneg).trans hND
  have hCSixMulLogHTLeN : (c₆ : ℝ) * Real.log (h * sc.T) ≤ sc.n := by
    have h1 : (c₆ : ℝ) * Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hCSixLeC) hLogHTNonneg
    linarith only [h1, hStAux, hn1]
  have hDAddNonneg : 0 ≤ D + sc.T ^ cFive := add_nonneg hD0 (pow_nonneg hTPos4.le _)
  have hDAddLe : D + sc.T ^ cFive ≤ h * sc.T := by
    linarith only [le_mul_of_one_le_left hDAddNonneg hN1, hNDLe, hOneLeHT]
  obtain ⟨sixWitness⟩ := hKLe7 (Θ ^ (C₅ + 1)) B x w sc h η sc.n m r σ₀ N' eq eq₂ (2 ^ e₃) k₀
    (fun α => weightedBandProfile r (g α.1) α.2) (fun α => auxiliaryBandProfile r η k₀ α.2) (D + sc.T ^ cFive) (R + Θ ^ C₅)
    (o + sc.T ^ (-(9 / 10 : ℝ))) (C₅ * Real.sqrt ((m + 1) * Fintype.card (σ₀ × Fin (r + 1))))
    (e + PrimePowerApproximation.lowDigitSum sc 9) (U - cFive * Real.log sc.T) (δ + PrimePowerApproximation.lowDigitSum sc 9) (C₅ * δ₁ + C₅ * em + PrimePowerApproximation.lowDigitSum sc 9)
    (sc.T ^ (1 / 1000 : ℝ)) (const2 + 20) em (ZetaTheory.SieveParams.IndexSize.scaleParameters_mono hx hCSixLeC hS) rfl hAdmissiblePow hThetaPowLeN2 hNPrimeLeSq hNDLe hmn
    hEtaPos hEtaLe5 hComponentCondition hWithinShift hk₀ hCSixMulLogHTLeN (hYCubePowMulLeTwoPow.trans (h31.trans hTwoPowLe4)) hη (hProductLeU.trans cSix) hQAuxBound
    (by exact_mod_cast hPowBound9.trans hTwoPowLe4) (by exact_mod_cast hYCubePowMulLeTwoPow) (hLogLe35.trans cSix)
    (by linarith only [hR1, Real.rpow_nonneg hThetaPos.le C₅]) (hThetaPowAux R hEvalRZero) hNonzero hrn rfl hDAddNonneg hDAddLe
    (by linarith only [he0, hLowDigitSumNonneg]) (by linarith only [he, hLowDigitLe3]) (by linarith only [hONonneg, hTNegNineTenthsNonneg2])
    (by linarith only [ho, hScaleAux]) (by linarith only [hDeltaLower3, hLowDigitSumNonneg]) (by linarith only [hUnitNondegenerate, hC5LogLe, hRAux, hTRootNonneg])
    (by linarith only [hScaledSum4, hC5LogNonneg])
    (add_nonneg (add_nonneg (mul_nonneg (by linarith only [hCFiveBound]) hFirstNonneg4) (mul_nonneg (by linarith only [hCFiveBound]) hSecondNonneg4)) hLowDigitSumNonneg)
    hSecondNonneg4 (by linarith only [hLambdaLower3]) hΛ fiveWitness
  have hsq : (1 : ℝ) ≤ Real.sqrt N' := Real.one_le_sqrt.mpr hN1
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hEqMulLogTwoNonneg : 0 ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hLogTwoNonneg
  have hL : (eq : ℝ) * Real.log 2 ≤ eq₂ * Real.log 2 + sc.n := by
    have h1 : (eq : ℝ) ≤ eq₂ + sc.n := by exact_mod_cast heq
    have h2 : (sc.n : ℝ) * Real.log 2 ≤ sc.n := mul_le_of_le_one_right (by linarith only [hn1]) hLogTwoLeOne
    nlinarith only [h1, h2, hLogTwoNonneg]
  have hDigitSumLogSqLeNSq : PrimePowerApproximation.lowDigitSum sc 9 * sc.n * ((eq : ℝ) * Real.log 2) ^ 2 ≤ (sc.n : ℝ) ^ 2 := by
    have hEqLogTwoSqLeThetaSq : ((eq : ℝ) * Real.log 2) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hEqMulLogTwoNonneg hLogLe35 2
    calc PrimePowerApproximation.lowDigitSum sc 9 * sc.n * ((eq : ℝ) * Real.log 2) ^ 2 ≤ PrimePowerApproximation.lowDigitSum sc 9 * sc.n * Θ ^ 2 :=
          mul_le_mul_of_nonneg_left hEqLogTwoSqLeThetaSq (mul_nonneg hLowDigitSumNonneg (by linarith only [hn1]))
      _ = sc.n * (PrimePowerApproximation.lowDigitSum sc 9 * Θ ^ 2) := by ring
      _ ≤ sc.n * 1 := mul_le_mul_of_nonneg_left hDigitSumThetaSqLeOne (by linarith only [hn1])
      _ ≤ (sc.n : ℝ) ^ 2 := by nlinarith only [hn1]
  have hX2 : 0 ≤ X + (sc.n : ℝ) ^ 2 := add_nonneg hX (sq_nonneg _)
  refine nonempty_of_weaken_bounds sixWitness ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine le_trans (ZetaTheory.DefectVanishesOn.ReplicatedWeightEstimates.height_bound_or_degenerate (σ₀ := σ₀) (r := r) (N' := N')
      (fun α => WeightSystem.wt (profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)) η m 0 (topScaleIndex η))
      (fun α => WeightSystem.wt (cappedProfile (weightedBandProfile r (g α.1) α.2) (1 / 2)) η m 0 (topScaleIndex η))
      (fun α => WeightSystem.wt (weightedBandProfile r (g α.1) α.2) η m 0 (topScaleIndex η)) (by linarith only [hOneLeH]) hN1 hX hL hn1 hmn he0 hEBound18
      hLowDigitSumNonneg hDigitSumLogSqLeNSq (hTPowLe5.trans hS.hPowLeH) (by linarith only [hCSix]) hDLe10 (fun α => wt_cap_add_excess _ _ _ _ _ _)
      (fun α => ⟨wt_nonneg _ hEtaPos.le _ _ _, half_profile_weight_le_twice_m (hComponentCondition α) hEtaPos hEtaLe5⟩)) ?_
    have h1 : (4 * C₆ + 4) * h * (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) * (X + (sc.n : ℝ) ^ 2) ≤
        C * h * (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) * (X + (sc.n : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ hX2
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith only [hCombinedLeC, hC56Nonneg, hCFiveBound, hCSix]) (by linarith only [hOneLeH])
    linarith only [h1]
  · exact mul_le_mul_of_nonneg_right (by linarith only [hThetaPowAddLe]) hNPrimeNonneg
  · nlinarith only [mul_le_mul_of_nonneg_right hsq hTNegNineTenthsNonneg2]
  · exact mul_le_mul_of_nonneg_right (by linarith only [hCombinedLeC, hC56Nonneg, hCFiveBound, hCSix]) (Real.sqrt_nonneg _)
  · have h1 := mul_le_mul_of_nonneg_right (show C₆ + 1 ≤ C by linarith only [hCombinedLeC, hC56Nonneg, hCFiveBound, hCSix]) (add_nonneg he0 hLowDigitSumNonneg)
    linarith only [h1, he0]
  · have h1 : ((cFive : ℝ) + c₆) * Real.log sc.T ≤ c * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : cFive + c₆ ≤ c)) hLogTNonneg
    linarith only [h1]
  · have h1 := mul_le_mul_of_nonneg_right (show C₆ + 1 ≤ C by linarith only [hCombinedLeC, hC56Nonneg, hCFiveBound, hCSix]) (add_nonneg hDeltaLower3 hLowDigitSumNonneg)
    linarith only [h1, hDeltaLower3]
  · have h1 := mul_le_mul_of_nonneg_right (show C₅ ≤ C by linarith only [hCombinedLeC, hC56Nonneg, hCSix, hCFiveBound]) (add_nonneg hFirstNonneg4 hSecondNonneg4)
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ C by linarith only [hCombinedLeC, hC56Nonneg, hCSix, hCFiveBound]) hLowDigitSumNonneg
    linarith only [h1, h2]
  · have h1 : const2 + 20 + (Θ ^ (C₅ + 1)) ^ C₆ ≤ const2 + Θ ^ C := by linarith only [hThetaPowAddLe]
    have h2 : C₆ * (N' : ℝ) ≤ C * N' := mul_le_mul_of_nonneg_right        (by linarith only [hCombinedLeC, hC56Nonneg, hCFiveBound, hCSix]) hNPrimeNonneg
    exact mul_le_mul h2 h1 (by linarith only [hLambdaLower3, Real.rpow_nonneg   (Real.rpow_nonneg hThetaPos.le (C₅ + 1)) C₆])
      (mul_nonneg (by linarith only [hCombinedLeC, hC56Nonneg, hCSix, hCFiveBound]) hNPrimeNonneg)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hCombinedLeC, hC56Nonneg, hCFiveBound, hCSix]) hNPrimeNonneg) hSecondNonneg4

end ZetaTheory.DefectVanishesOn.BlockApproximation
