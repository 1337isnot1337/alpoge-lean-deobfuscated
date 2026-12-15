/- Reading edition
Combines profile bounds, scalar compatibility with stacking, and error estimates to
approximate the rescaled modulus change by a stack of admissible approximants.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.R.RescaledModulusChangeStage
public import P.Zeta.R.RescaledExcessProfileIdentities
public import P.Zeta.C.CappedExcessProfileBounds
public import P.Zeta.T.TopScaleProfileExistence
public import P.Zeta.C.ConcentratedProfileSupportBounds
public import P.Zeta.M.ModulusChangeForCappedStacks
public import P.Zeta.R.RegularScalingApprox
public import P.Zeta.C.ControlledApproximationStability

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.RescaledModulusStage

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem scaled_cap_withinBounds {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) {c θ : ℝ≥0} (hMulLeOne2 : c * θ ≤ 1) :
    (scaleProfile2 c (cappedProfile P θ)).withinBounds m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hLast => ?_⟩
  · simp only [scaleProfile2, cappedProfile]
    exact mul_le_mul_of_nonneg_left (min_le_min (h1 k hjj') le_rfl) (by positivity)
  · simp only [scaleProfile2, cappedProfile]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hMulLeOne2
  · simp [scaleProfile2, cappedProfile, h3 j k hj]
  · refine h4 j k fun h0 => hLast ?_
    simp [scaleProfile2, cappedProfile, h0]

theorem smul_stack_apply {w : Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (c : ℝ≥0) (F : ∀ α, StructuralData w (Γ α)) (X : SampleDomain → ∀ α, Γ α) :
    (StructuralData.smul c (StructuralData.stack F)).Y X = (StructuralData.stack fun α => StructuralData.smul c (F α)).Y X := by
  show c • coneSum Finset.univ (fun α => (F α).Y fun o => X o α) =
    coneSum Finset.univ fun α => c • (F α).Y fun o => X o α
  exact ZeroEstimates.smul_box_sum _ _ _

theorem controlledApprox_trans {w : Setup2} {Γ : Type} [Fintype Γ] {y y' y'' : StructuralData w Γ} {e e' : ℝ} (h : ControlledApprox y y' e)
    (h' : ControlledApprox y' y'' e') : ControlledApprox y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem lowDigitSum_three_two_le_nine {sc : InfiniteDepthScaling} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) :
    10 * PrimePowerApproximation.lowDigitSum sc 3 + 11 * PrimePowerApproximation.lowDigitSum sc 2 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h23 : PrimePowerApproximation.lowDigitSum sc 2 ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have h21 : (21 : ℝ) ≤ sc.T ^ (1 / 30 : ℝ) := by
    rw [show (1 / 30 : ℝ) = (30 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos (by norm_num) hTPos4.le (by norm_num),
      show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (le_trans (by norm_num : (21 : ℝ) ^ 30 ≤ 10 ^ 40) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have hsplit : PrimePowerApproximation.lowDigitSum sc 3 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_add hTPos4]
    congr 1
    ring
  have hRpowLeInv : sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ (21 : ℝ)⁻¹ := by
    rw [Real.rpow_neg hTPos4.le]
    exact inv_anti₀ (by norm_num) (h21.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)))
  have hpos : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    unfold PrimePowerApproximation.lowDigitSum
    positivity
  have h1 : 21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ 1 :=
    calc 21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ 21 * (21 : ℝ)⁻¹ := by gcongr
      _ = 1 := by norm_num
  calc 10 * PrimePowerApproximation.lowDigitSum sc 3 + 11 * PrimePowerApproximation.lowDigitSum sc 2 ≤ 21 * PrimePowerApproximation.lowDigitSum sc 3 := by linarith
    _ = PrimePowerApproximation.lowDigitSum sc 9 * (21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)))                 := by
        rw [hsplit]
        unfold PrimePowerApproximation.lowDigitSum
        ring
    _ ≤ PrimePowerApproximation.lowDigitSum sc 9 * 1 := mul_le_mul_of_nonneg_left h1 hpos
    _ = PrimePowerApproximation.lowDigitSum sc 9 := mul_one _

theorem exists_controlled_stack_approx (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ Condition const2 em →
    ∀ Y : ProfileComparisonData w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2))
      (fun α => auxiliaryBandProfile r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2 em,
    ∃ ζ : ∀ α : σ₀ × Fin (r + 1), CellStableFamily w sc q ((taperedBlockWeight r (g α.1) α.2).toBoundedStep h η),
      (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) ∧
        ControlledApprox (rescaledModulusChange q₁ Y.y) (StructuralData.stack fun α => (ζ α).toStructuralData)
          ((10 * e + PrimePowerApproximation.lowDigitSum sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨constG, hG⟩ := HalfThresholdStage.TopScaleProfileExistence.topScale_profile_existence hH
  refine ⟨max constG 20, fun ce hce => ?_⟩
  obtain ⟨cG, hGBound⟩ := hG ce (le_trans (le_max_left _ _) hce)
  refine ⟨max cG 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ Condition const2 em H Y
  have hTwentyLeCe : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have hThreeThousandLeC : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have hConstBound := hGBound c (le_trans (le_max_left _ _) hc)
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := H.step.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hHundredLeTheta
  have hThetaPowLeT : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta hThreeThousandLeC) H.step.pow_le
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hThetaSqLeRoot : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hTPos4.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ hOneLeTheta (by norm_num)) hThetaPowLeT
  have hHundredThetaLe : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have key : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have hHugeLeT : (10 : ℝ) ^ 5000 ≤ sc.T :=
    calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
      _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
      _ ≤ Θ ^ 3000 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
      _ ≤ sc.T := hThetaPowLeT
  have hLowDigitDef : PrimePowerApproximation.isAdmissible2 sc := by
    unfold PrimePowerApproximation.isAdmissible2
    refine ⟨hHugeLeT, le_trans H.step.hSymm key, ?_⟩
    rw [H.scale9.eEq, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hTPos4.le, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hTPos4 _) (pow_le_pow_right₀ hOneLeT5 hTwentyLeCe)
  have hCardLeRoot : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := H.step.names.trans key
  have hTRootLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT5
  have hQPos2 : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hQOnePos : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have hQ1LeQ : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right hQOnePos.le hOneLeTPowTen) H.qBound2
  have hqOneTPowLeQ : (q₁ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 (by norm_num)) hQOnePos.le) H.qBound2
  have hlq : Real.log q ≤ Θ := H.qCondition
  have hLogQ1Le : Real.log q₁ ≤ Θ := (Real.log_le_log hQOnePos hQ1LeQ).trans H.qCondition
  have hLogTLeTheta : Real.log sc.T ≤ Θ := by
    have h1 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT5) H.scale9.hPowLeH
    calc Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hTPos4 (le_mul_of_one_le_left hTPos4.le h1)
      _ ≤ Θ := H.step.hT
  have hLogTwoLtOne : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨N, hN1, hNPos, hLogNLe⟩ : ∃ N : ℕ, sc.T ≤ N ∧ (0 : ℝ) < N ∧ Real.log N ≤ 1 + Θ := by
    refine ⟨⌈sc.T⌉₊, Nat.le_ceil _, lt_of_lt_of_le hTPos4 (Nat.le_ceil _), ?_⟩
    have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := Nat.ceil_le_two_mul (le_trans (by norm_num) hOneLeT5)
    calc Real.log ⌈sc.T⌉₊ ≤ Real.log (2 * sc.T) := Real.log_le_log (lt_of_lt_of_le hTPos4 (Nat.le_ceil _)) hN2
      _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) hTPos4.ne'
      _ ≤ 1 + Θ := by linarith
  have hNNatPos : 0 < N := Nat.cast_pos.mp hNPos
  obtain ⟨Q, hQNatPos, hQ, hLogQBound⟩ : ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ 11 * Θ + 10 := by
    refine ⟨q * N ^ 10, Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (pow_pos hNNatPos _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTPos4.le hN1 10) hQPos2.le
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
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTPos4.le hN1 10) hQPos.le
    · push_cast
      rw [Real.log_mul hQPos.ne' (pow_ne_zero _ hNPos.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q₂ := ⟨hQ2Pos.ne'⟩
  have hLogUpperQLeTRoot : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogQ2LeRoot : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hqOneLeQ : (q₁ : ℝ) ≤ Q := hQ1LeQ.trans (le_trans (le_mul_of_one_le_right hQPos2.le hOneLeTPowTen) hQ)
  have hqOneLeQTwo : (q₁ : ℝ) ≤ Q₂ := hqOneLeQ.trans (le_trans (le_mul_of_one_le_right hQPos.le hOneLeTPowTen) hQ₂)
  have hBoundedStep : ∀ P : WeightSystem, P.withinBounds m 0 (topScaleIndex η) → ∀ f : ℕ → ℝ → ℝ≥0, P.toBoundedStep h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₁ : ℝ) ≤ Q' → Real.log Q' ≤ Θ → ∃ ζ : CellStableFamily w sc Q' f, PrimePowerApproximation.CellApproximationBounds ζ := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (hConstBound Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q₁ H.scale9 H.step H.mLeN H.qOneLower P hP).1
      Q' h1 h2
  have hBoundedStep2 : ∀ P : WeightSystem, P.withinBounds m 0 (topScaleIndex η) → ∀ f : ℕ → ℝ → ℝ≥0, P.toBoundedStep h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₁ : ℝ) ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.VanishingWeights sc Q' f) := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (hConstBound Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q₁ H.scale9 H.step H.mLeN H.qOneLower P hP).2
      Q' h1 (h2.trans hTRootLeT)
  have ha : ∀ α : σ₀ × Fin (r + 1), (profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).withinBounds m 0 (topScaleIndex η) := fun α =>
    HalfThresholdStage.ProfileOperationBounds.withinBounds_profileExcess (BlockApproximation.layer_profile_within_bounds H.hOneLeR2 (fun k => H.depth.1 α.1 k)
      (fun k hk => BlockApproximation.support_lt_top_scale_index H.etaPos H.depth α.1 k hk) α.2) (1 / 2)
  have hMulLeOne2 : (10 : ℝ≥0) * (1 / 10) ≤ 1 := by norm_num
  obtain ⟨ζ, hζ, hZetaProp⟩ := Y.controlled_approx_of_same_point
  suffices hGeneral : ∀ ac : σ₀ × Fin (r + 1) → ℕ → ℝ → ℝ≥0,
      ac = (fun α => (10 : ℝ≥0) • fun j μ =>
        min ((profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η j μ) (1 / 10)) →
      ∃ zeta6 : ∀ α, CellStableFamily w sc q (ac α), (∀ α, PrimePowerApproximation.CellApproximationBounds (zeta6 α)) ∧
        ControlledApprox (rescaledModulusChange q₁ Y.y) (StructuralData.stack fun α => (zeta6 α).toStructuralData)
          ((10 * e + PrimePowerApproximation.lowDigitSum sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) by
    exact hGeneral (fun α => (taperedBlockWeight r (g α.1) α.2).toBoundedStep h η) (funext fun α => by
      rw [excessProfile_eq_scaled_cap r H.hOneLeR2 (g α.1) α.2 (Nat.lt_succ_iff.mp α.2.isLt),
        HalfThresholdStage.ProfileOperationBounds.toBoundedStep_scaled, HalfThresholdStage.ProfileOperationBounds.to_bounded_step_min_const])
  intro ac hac
  subst hac
  choose hLower7 hLowerApprox2 using fun α => hBoundedStep _ (HalfThresholdStage.ProfileOperationBounds.withinBounds_cappedProfile (ha α) (1 / 10)) _
    (HalfThresholdStage.ProfileOperationBounds.to_bounded_step_min_const _ (1 / 10) h η) q hQ1LeQ hlq
  choose upperFamily hRangeAux3 using fun α => hBoundedStep _ (HalfThresholdStage.ProfileOperationBounds.withinBounds_profileExcess (ha α) (1 / 10)) _
    (HalfThresholdStage.ProfileOperationBounds.to_bounded_step_sub_const _ (1 / 10) h η) q₁ le_rfl hLogQ1Le
  choose residualFamily hResidualFamily using fun α => hBoundedStep _ (HalfThresholdStage.ProfileOperationBounds.withinBounds_profileExcess (ha α) (1 / 10)) _
    (HalfThresholdStage.ProfileOperationBounds.to_bounded_step_sub_const _ (1 / 10) h η) q hQ1LeQ hlq
  choose hFamilyLeft hFamilyBound4 using fun α => hBoundedStep _
    (HalfThresholdStage.ProfileOperationBounds.withinBounds_scaleProfile_of_le_one (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
    (HalfThresholdStage.ProfileOperationBounds.toBoundedStep_scaled (1 / 2) _ h η) q hQ1LeQ hlq
  choose hFamilyRight hFamilyBoundAux using fun α => hBoundedStep _
    (HalfThresholdStage.ProfileOperationBounds.withinBounds_half_add (ha α) (HalfThresholdStage.ProfileOperationBounds.withinBounds_cappedProfile (ha α) (1 / 10))) _
    (HalfThresholdStage.ProfileOperationBounds.toBoundedStep_half_add_capped _ (1 / 10) h η) q hQ1LeQ hlq
  choose hFamilyAux3 hFamilyProps using fun α => hBoundedStep _
    (HalfThresholdStage.ProfileOperationBounds.withinBounds_half_add (ha α) (HalfThresholdStage.ProfileOperationBounds.withinBounds_profileExcess (ha α) (1 / 10))) _
    (HalfThresholdStage.ProfileOperationBounds.toBoundedStep_half_add_excess _ (1 / 10) h η) q hQ1LeQ hlq
  have hTransferAll := fun α => And.intro (hBoundedStep2 _ (ha α) _ rfl Q hqOneLeQ hLogUpperQLeTRoot)
    (And.intro (hBoundedStep2 _ (HalfThresholdStage.ProfileOperationBounds.withinBounds_cappedProfile (ha α) (1 / 10)) _
        (HalfThresholdStage.ProfileOperationBounds.to_bounded_step_min_const _ (1 / 10) h η) Q hqOneLeQ hLogUpperQLeTRoot)
      (hBoundedStep2 _ (HalfThresholdStage.ProfileOperationBounds.withinBounds_profileExcess (ha α) (1 / 10)) _
        (HalfThresholdStage.ProfileOperationBounds.to_bounded_step_sub_const _ (1 / 10) h η) Q hqOneLeQ hLogUpperQLeTRoot))
  have hTransferHalf := fun α => And.intro
    (hBoundedStep2 _ (HalfThresholdStage.ProfileOperationBounds.withinBounds_scaleProfile_of_le_one (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
      (HalfThresholdStage.ProfileOperationBounds.toBoundedStep_scaled (1 / 2) _ h η) Q hqOneLeQ hLogUpperQLeTRoot)
    (And.intro (hBoundedStep2 _ (HalfThresholdStage.ProfileOperationBounds.withinBounds_half_add (ha α) (HalfThresholdStage.ProfileOperationBounds.withinBounds_cappedProfile (ha α) (1 / 10))) _
        (HalfThresholdStage.ProfileOperationBounds.toBoundedStep_half_add_capped _ (1 / 10) h η) Q hqOneLeQ hLogUpperQLeTRoot)
      (hBoundedStep2 _ (HalfThresholdStage.ProfileOperationBounds.withinBounds_half_add (ha α) (HalfThresholdStage.ProfileOperationBounds.withinBounds_profileExcess (ha α) (1 / 10))) _
        (HalfThresholdStage.ProfileOperationBounds.toBoundedStep_half_add_excess _ (1 / 10) h η) Q hqOneLeQ hLogUpperQLeTRoot))
  have hTransferTenth := fun α => hBoundedStep2 _ (HalfThresholdStage.ProfileOperationBounds.withinBounds_cappedProfile (ha α) (1 / 10)) _
    (HalfThresholdStage.ProfileOperationBounds.to_bounded_step_min_const _ (1 / 10) h η) Q₂ hqOneLeQTwo hLogQ2LeRoot
  have hTInvLeTenth : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) sc.hundred_le_T
    norm_num at h1 ⊢
    linarith
  have hApproxAux := PrimePowerApproximation.controlled_approx_change_modulus_stack (w := w) (sc := sc) (q := fun _ : σ₀ × Fin (r + 1) => q)
    (q' := fun _ : σ₀ × Fin (r + 1) => q₁) (Q := fun _ : σ₀ × Fin (r + 1) => Q)
    (a := fun α => (profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)).toBoundedStep h η) (θ := 1 / 10) hTInvLeTenth (by rw [← NNReal.coe_le_coe]; norm_num)
    hLowDigitDef hCardLeRoot ζ hLower7 upperFamily residualFamily hζ hLowerApprox2 hRangeAux3 hResidualFamily hFamilyLeft hFamilyRight hFamilyAux3 hFamilyBound4 hFamilyBoundAux hFamilyProps (fun _ => hqOneTPowLeQ) (fun _ => hQ)
    (fun _ => hLogUpperQLeTRoot) hTransferAll hTransferHalf (fun _ => Q₂) (fun _ => hQ₂) (fun _ => hLogQ2LeRoot) hTransferTenth
  have hControlled := ZetaTheory.TransferCertificate.ControlledApprox.changeModulus (1 / 10) (fun _ : σ₀ × Fin (r + 1) => q₁) hZetaProp
  have hStepEq : ∀ P : WeightSystem, (scaleProfile2 10 (cappedProfile P (1 / 10))).toBoundedStep h η =
      (10 : ℝ≥0) • fun j μ => min (P.toBoundedStep h η j μ) (1 / 10) := fun P => by
    rw [HalfThresholdStage.ProfileOperationBounds.toBoundedStep_scaled, HalfThresholdStage.ProfileOperationBounds.to_bounded_step_min_const]
  have hBoundedStepEq : ∀ P : WeightSystem, (scaleProfile2 (1 / 2) (cappedProfile P (1 / 10) + scaleProfile2 10 (cappedProfile P (1 / 10)))).toBoundedStep h η =
      (1 / 2 : ℝ≥0) • ((fun j μ => min (P.toBoundedStep h η j μ) (1 / 10)) +
        (10 : ℝ≥0) • fun j μ => min (P.toBoundedStep h η j μ) (1 / 10)) := fun P => by
    rw [HalfThresholdStage.ProfileOperationBounds.to_bounded_step_half_add, hStepEq, HalfThresholdStage.ProfileOperationBounds.to_bounded_step_min_const]
  have hTenthAux := fun α => scaled_cap_withinBounds (ha α) hMulLeOne2
  have hCoordEstimate := fun α => HalfThresholdStage.ProfileOperationBounds.withinBounds_half_add (HalfThresholdStage.ProfileOperationBounds.withinBounds_cappedProfile (ha α) (1 / 10)) (hTenthAux α)
  choose zeta6 hHalfApprox using fun α => hBoundedStep _ (hTenthAux α) _ (hStepEq _) q hQ1LeQ hlq
  choose witnessFamily hZetaAux10 using fun α => hBoundedStep _ (hCoordEstimate α) _ (hBoundedStepEq _) q hQ1LeQ hlq
  have hApproxTen := fun α => PrimePowerApproximation.smul_regular_approx 10 hQ hLogUpperQLeTRoot hLowDigitDef
    (hBoundedStep2 _ (HalfThresholdStage.ProfileOperationBounds.withinBounds_cappedProfile (ha α) (1 / 10)) _
      (HalfThresholdStage.ProfileOperationBounds.to_bounded_step_min_const _ (1 / 10) h η) Q hqOneLeQ hLogUpperQLeTRoot).some
    (hBoundedStep2 _ (hTenthAux α) _ (hStepEq _) Q hqOneLeQ hLogUpperQLeTRoot).some (hBoundedStep2 _ (hCoordEstimate α) _ (hBoundedStepEq _) Q hqOneLeQ hLogUpperQLeTRoot).some
    (hZetaAux10 α) (hLowerApprox2 α) (hHalfApprox α)
  have hSmulApprox : ∀ α, ControlledApprox (StructuralData.smul 10 (hLower7 α).toStructuralData) (zeta6 α).toStructuralData (11 * PrimePowerApproximation.lowDigitSum sc 2) := fun α X hX =>
    ((hApproxTen α) X hX).trans (le_of_eq (by norm_num))
  have hpi := ZetaTheory.TransferCertificate.ControlledApprox.stack hSmulApprox
  have hErrNonneg : 0 ≤ 11 * PrimePowerApproximation.lowDigitSum sc 2 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hsum : Real.sqrt (∑ _α : σ₀ × Fin (r + 1), (11 * PrimePowerApproximation.lowDigitSum sc 2) ^ 2) =
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (11 * PrimePowerApproximation.lowDigitSum sc 2) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hErrNonneg]
  have hb := lowDigitSum_three_two_le_nine hHugeLeT
  have hs : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  refine ⟨zeta6, hHalfApprox, fun X hX => ?_⟩
  have h1 := (ZetaTheory.TransferCertificate.ControlledApprox.smul 10 (controlledApprox_trans hControlled hApproxAux)) X hX
  have h2 : dist ((StructuralData.smul 10 (StructuralData.stack fun α => (hLower7 α).toStructuralData)).Y X) ((StructuralData.stack fun α => (zeta6 α).toStructuralData).Y X) ≤
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (11 * PrimePowerApproximation.lowDigitSum sc 2) := by
    rw [smul_stack_apply]
    exact (hpi X hX).trans (le_of_eq hsum)
  refine (dist_triangle _ ((StructuralData.smul 10 (StructuralData.stack fun α => (hLower7 α).toStructuralData)).Y X) _).trans ?_
  refine (add_le_add h1 h2).trans ?_
  have hbs := mul_le_mul_of_nonneg_right hb hs
  have hTenCast : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
  rw [hTenCast]
  nlinarith [hbs, hs]

end ZetaTheory.DefectVanishesOn.RescaledModulusStage
