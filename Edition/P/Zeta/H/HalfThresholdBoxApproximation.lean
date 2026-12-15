/- Reading edition
Approximates the half-threshold lift by the box product of lower and upper stacks with
error bounded by the stage error plus a low digit sum, scaled by √|σ|.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.H.HalfThresholdLiftStage
public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.C.CappedExcessProfileBounds
public import P.Zeta.T.TopScaleProfileExistence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.HalfThresholdStage

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem lower_upper_stack_approximation_bound (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → WeightSystem)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ Condition const2 em →
    ∀ Y : ProfileComparisonData w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2 em,
    ∃ (hLower7 : ∀ α, CellStableFamily w sc q ((cappedProfile (a α) (1 / 2)).toBoundedStep h η))
      (upperFamily : ∀ α, CellStableFamily w sc q₂ ((profileExcess (a α) (1 / 2)).toBoundedStep h η)),
    (∀ α, PrimePowerApproximation.CellApproximationBounds (hLower7 α)) ∧ (∀ α, PrimePowerApproximation.CellApproximationBounds (upperFamily α)) ∧
    ControlledApprox (PrimePowerApproximation.thresholdLift (1 / 2) (fun _ : σ => q₂) Y.y) (StructuralData.box (StructuralData.stack fun α => (hLower7 α).toStructuralData) (StructuralData.stack fun α => (upperFamily α).toStructuralData))
      ((e + PrimePowerApproximation.lowDigitSum sc 9) * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨cG2, hG⟩ := TopScaleProfileExistence.topScale_profile_existence hH
  refine ⟨max cG2 20, fun ce hce => ?_⟩
  obtain ⟨cG, hGBound⟩ := hG ce (le_trans (le_max_left _ _) hce)
  refine ⟨max cG 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ Condition const2 em H Y
  have hTwentyLeCe : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have hThreeThousandLeC : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have hConstBound := hGBound c (le_trans (le_max_left _ _) hc)
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := H.step.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hHundredLeTheta
  have hThetaPowLeT : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta hThreeThousandLeC) H.step.pow_le
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hThetaSqLeRoot : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hTPos.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ hOneLeTheta (by norm_num)) hThetaPowLeT
  have hHundredThetaLe : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have key : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have hLowDigitDef : PrimePowerApproximation.isAdmissible2 sc := by
    unfold PrimePowerApproximation.isAdmissible2
    refine ⟨?_, le_trans H.step.hSymm key, ?_⟩
    · calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
        _ ≤ Θ ^ 3000 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
        _ ≤ sc.T := hThetaPowLeT
    · rw [H.scale9.eEq, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hTPos.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT hTwentyLeCe)
  have hCardLeTPow : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := H.step.names.trans key
  have hTRootLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
  have hqThreeLe : (q₃ : ℝ) ≤ q₁' := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen) H.hQThreeScale
  have hQOnePrimeLeQTwo2 : (q₁' : ℝ) ≤ q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen) H.hQOnePrimeLeQTwo
  have hqTwoLe : (q₂ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen) H.hQTwoScale
  have hQThreeLeQTwo : (q₃ : ℝ) ≤ q₂ := hqThreeLe.trans hQOnePrimeLeQTwo2
  have hQThreeLeQ : (q₃ : ℝ) ≤ q := hQThreeLeQTwo.trans hqTwoLe
  have hQPos2 : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq2Pos : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have hQTwoMulTFourLeQ : (q₂ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by norm_num)) hq2Pos.le) H.hQTwoScale
  have hlq : Real.log q ≤ Θ := H.qCondition
  have hLogQTwoLeTheta : Real.log q₂ ≤ Θ := (Real.log_le_log hq2Pos hqTwoLe).trans H.qCondition
  have hLogTLeTheta : Real.log sc.T ≤ Θ := by
    have h1 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT) H.scale9.hPowLeH
    calc Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hTPos (le_mul_of_one_le_left hTPos.le h1)
      _ ≤ Θ := H.step.hT
  have hLogTwoLtOne : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨N, hN1, hNPos, hLogNLe⟩ : ∃ N : ℕ, sc.T ≤ N ∧ (0 : ℝ) < N ∧ Real.log N ≤ 1 + Θ := by
    refine ⟨⌈sc.T⌉₊, Nat.le_ceil _, lt_of_lt_of_le hTPos (Nat.le_ceil _), ?_⟩
    have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by have := Nat.ceil_lt_add_one hTPos.le; linarith
    calc Real.log ⌈sc.T⌉₊ ≤ Real.log (2 * sc.T) := Real.log_le_log (lt_of_lt_of_le hTPos (Nat.le_ceil _)) hN2
      _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) hTPos.ne'
      _ ≤ 1 + Θ := by linarith
  have hNNatPos : 0 < N := Nat.cast_pos.mp hNPos
  obtain ⟨Q, hQNatPos, hQ, hLogQBound⟩ : ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ 11 * Θ + 10 := by
    refine ⟨q * N ^ 10, Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (pow_pos hNNatPos _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTPos.le hN1 10) hQPos2.le
    · push_cast
      rw [Real.log_mul hQPos2.ne' (pow_ne_zero _ hNPos.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q := ⟨hQNatPos.ne'⟩
  have hQPos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQNatPos
  obtain ⟨Q₂, hQ2Pos, hQ₂, hLogQ2Bound⟩ : ∃ Q₂ : ℕ, 0 < Q₂ ∧ (Q : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      Real.log Q₂ ≤ 21 * Θ + 20 := by
    refine ⟨Q * N ^ 10, Nat.mul_pos hQNatPos (pow_pos hNNatPos _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTPos.le hN1 10) hQPos.le
    · push_cast
      rw [Real.log_mul hQPos.ne' (pow_ne_zero _ hNPos.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q₂ := ⟨hQ2Pos.ne'⟩
  have hLogUpperQLeTRoot : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogQ2LeRoot : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hQThreeLeBigQ : (q₃ : ℝ) ≤ Q := hQThreeLeQ.trans (le_trans (le_mul_of_one_le_right hQPos2.le hOneLeTPowTen) hQ)
  have hQThreeLeBigQTwo : (q₃ : ℝ) ≤ Q₂ := hQThreeLeBigQ.trans (le_trans (le_mul_of_one_le_right hQPos.le hOneLeTPowTen) hQ₂)
  have hBoundedStep : ∀ P : WeightSystem, P.withinBounds m 0 (topScaleIndex η) → ∀ f : ℕ → ℝ → ℝ≥0, P.toBoundedStep h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₃ : ℝ) ≤ Q' → Real.log Q' ≤ Θ → ∃ ζ : CellStableFamily w sc Q' f, PrimePowerApproximation.CellApproximationBounds ζ := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (hConstBound Θ B x w sc h η (Fintype.card σ) m q₃ H.scale9 H.step H.mLeN H.hQLower14 P hP).1 Q' h1 h2
  have hBoundedStep2 : ∀ P : WeightSystem, P.withinBounds m 0 (topScaleIndex η) → ∀ f : ℕ → ℝ → ℝ≥0, P.toBoundedStep h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₃ : ℝ) ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.VanishingWeights sc Q' f) := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (hConstBound Θ B x w sc h η (Fintype.card σ) m q₃ H.scale9 H.step H.mLeN H.hQLower14 P hP).2 Q' h1
      (h2.trans hTRootLeT)
  have ha := H.hAWithin
  obtain ⟨ζ, hζ, hZetaProp⟩ := Y.controlled_approx_of_same_point
  suffices hReduction : ∀ (am ar : σ → ℕ → ℝ → ℝ≥0),
      am = (fun α j μ => min ((a α).toBoundedStep h η j μ) (1 / 2)) →
      ar = (fun α j μ => (a α).toBoundedStep h η j μ - 1 / 2) →
      ∃ (hLower7 : ∀ α, CellStableFamily w sc q (am α)) (upperFamily : ∀ α, CellStableFamily w sc q₂ (ar α)),
        (∀ α, PrimePowerApproximation.CellApproximationBounds (hLower7 α)) ∧ (∀ α, PrimePowerApproximation.CellApproximationBounds (upperFamily α)) ∧
        ControlledApprox (PrimePowerApproximation.thresholdLift (1 / 2) (fun _ : σ => q₂) Y.y)
          (StructuralData.box (StructuralData.stack fun α => (hLower7 α).toStructuralData) (StructuralData.stack fun α => (upperFamily α).toStructuralData))
          ((e + PrimePowerApproximation.lowDigitSum sc 9) * Real.sqrt (Fintype.card σ)) by
    exact hReduction (fun α => (cappedProfile (a α) (1 / 2)).toBoundedStep h η) (fun α => (profileExcess (a α) (1 / 2)).toBoundedStep h η)
      (funext fun α => ProfileOperationBounds.to_bounded_step_min_const _ _ _ _) (funext fun α => ProfileOperationBounds.to_bounded_step_sub_const _ _ _ _)
  intro am ar ham har
  subst ham har
  choose hLower7 hLowerApprox2 using fun α => hBoundedStep _ (ProfileOperationBounds.withinBounds_cappedProfile (ha α) (1 / 2)) _
    (ProfileOperationBounds.to_bounded_step_min_const (a α) (1 / 2) h η) q hQThreeLeQ hlq
  choose upperFamily hRangeAux3 using fun α => hBoundedStep _ (ProfileOperationBounds.withinBounds_profileExcess (ha α) (1 / 2)) _
    (ProfileOperationBounds.to_bounded_step_sub_const (a α) (1 / 2) h η) q₂ hQThreeLeQTwo hLogQTwoLeTheta
  choose residualFamily hResidualFamily using fun α => hBoundedStep _ (ProfileOperationBounds.withinBounds_profileExcess (ha α) (1 / 2)) _
    (ProfileOperationBounds.to_bounded_step_sub_const (a α) (1 / 2) h η) q hQThreeLeQ hlq
  choose hFamilyLeft hFamilyBound4 using fun α => hBoundedStep _ (ProfileOperationBounds.withinBounds_scaleProfile_of_le_one (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
    (ProfileOperationBounds.toBoundedStep_scaled (1 / 2) (a α) h η) q hQThreeLeQ hlq
  choose hFamilyRight hFamilyBoundAux using fun α => hBoundedStep _ (ProfileOperationBounds.withinBounds_half_add (ha α) (ProfileOperationBounds.withinBounds_cappedProfile (ha α) (1 / 2))) _
    (ProfileOperationBounds.toBoundedStep_half_add_capped (a α) (1 / 2) h η) q hQThreeLeQ hlq
  choose hFamilyAux3 hFamilyProps using fun α => hBoundedStep _ (ProfileOperationBounds.withinBounds_half_add (ha α) (ProfileOperationBounds.withinBounds_profileExcess (ha α) (1 / 2))) _
    (ProfileOperationBounds.toBoundedStep_half_add_excess (a α) (1 / 2) h η) q hQThreeLeQ hlq
  have hTransferFull := fun α => And.intro (hBoundedStep2 _ (ha α) _ rfl Q hQThreeLeBigQ hLogUpperQLeTRoot)
    (And.intro (hBoundedStep2 _ (ProfileOperationBounds.withinBounds_cappedProfile (ha α) (1 / 2)) _ (ProfileOperationBounds.to_bounded_step_min_const (a α) (1 / 2) h η) Q hQThreeLeBigQ hLogUpperQLeTRoot)
      (hBoundedStep2 _ (ProfileOperationBounds.withinBounds_profileExcess (ha α) (1 / 2)) _ (ProfileOperationBounds.to_bounded_step_sub_const (a α) (1 / 2) h η) Q hQThreeLeBigQ hLogUpperQLeTRoot))
  have hTransferHalf := fun α => And.intro
    (hBoundedStep2 _ (ProfileOperationBounds.withinBounds_scaleProfile_of_le_one (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
      (ProfileOperationBounds.toBoundedStep_scaled (1 / 2) (a α) h η) Q hQThreeLeBigQ hLogUpperQLeTRoot)
    (And.intro (hBoundedStep2 _ (ProfileOperationBounds.withinBounds_half_add (ha α) (ProfileOperationBounds.withinBounds_cappedProfile (ha α) (1 / 2))) _
        (ProfileOperationBounds.toBoundedStep_half_add_capped (a α) (1 / 2) h η) Q hQThreeLeBigQ hLogUpperQLeTRoot)
      (hBoundedStep2 _ (ProfileOperationBounds.withinBounds_half_add (ha α) (ProfileOperationBounds.withinBounds_profileExcess (ha α) (1 / 2))) _
        (ProfileOperationBounds.toBoundedStep_half_add_excess (a α) (1 / 2) h η) Q hQThreeLeBigQ hLogUpperQLeTRoot))
  have hTransferScale := fun α => hBoundedStep2 _ (ProfileOperationBounds.withinBounds_cappedProfile (ha α) (1 / 2)) _
    (ProfileOperationBounds.to_bounded_step_min_const (a α) (1 / 2) h η) Q₂ hQThreeLeBigQTwo hLogQ2LeRoot
  have hTInvLeHalf : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) sc.hundred_le_T
    norm_num at h1 ⊢
    linarith
  have hsplit := PrimePowerApproximation.thresholdLift_approx_box (w := w) (sc := sc) (q := fun _ : σ => q) (q' := fun _ : σ => q₂)
    (Q := fun _ : σ => Q) (a := fun α => (a α).toBoundedStep h η) (θ := 1 / 2) hTInvLeHalf (by norm_num) hLowDigitDef hCardLeTPow
    ζ hLower7 upperFamily residualFamily hζ hLowerApprox2 hRangeAux3 hResidualFamily hFamilyLeft hFamilyRight hFamilyAux3 hFamilyBound4 hFamilyBoundAux hFamilyProps (fun _ => hQTwoMulTFourLeQ) (fun _ => hQ) (fun _ => hLogUpperQLeTRoot)
    hTransferFull hTransferHalf (fun _ : σ => Q₂) (fun _ => hQ₂) (fun _ => hLogQ2LeRoot) hTransferScale
  have hHalfStep := PrimePowerApproximation.ControlledApprox.thresholdLift (q' := fun _ : σ => q₂) (1 / 2) hZetaProp
  have hLeLowDigitSumNine : PrimePowerApproximation.thirdOrderTolerance sc ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    unfold PrimePowerApproximation.thirdOrderTolerance PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hs : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  refine ⟨hLower7, upperFamily, hLowerApprox2, hRangeAux3, fun X hX => ?_⟩
  refine (dist_triangle _ ((PrimePowerApproximation.thresholdLift (1 / 2) (fun _ : σ => q₂) (StructuralData.stack fun α => (ζ α).toStructuralData)).Y X) _).trans
    ((add_le_add (hHalfStep X hX) (hsplit X hX)).trans ?_)
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hLeLowDigitSumNine hs)

end ZetaTheory.DefectVanishesOn.HalfThresholdStage
