/- Reading edition
Combines bijectivity of shifts on product boxes with approximation error estimates to
compare a half-threshold lift against a stack scaled by one half.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.H.HalfThresholdLiftStage
public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.P.PointwiseWeightOrdering
public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.B.BalancedPullbackActionBounds
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.H.HalfThresholdAsymptoticMonotonicity
public import P.Zeta.S.SecondProfileVanishingWeights
public import P.Zeta.S.ScaledWeightStackThresholdLift
public import P.Zeta.P.PairShiftWraparoundCounting

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.HalfThresholdStage

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

private theorem graded_family_ext2 {w : Setup2} {Γ : Type} [Fintype Γ] {ξ ζ : StructuralData w Γ} (h : ξ.Y = ζ.Y) : ξ = ζ := by
  cases ξ
  cases ζ
  simp only at h
  subst h
  rfl

private theorem bijective_of_fixed_residues {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => liftAdd a d := by
  refine ⟨fun a a' h => ?_, fun b => ⟨fun α => b α - ((d α).val : ZMod (Q α)), ?_⟩⟩
  · funext α
    have := congrFun h α
    simp only [liftAdd] at this
    exact add_right_cancel this
  · funext α
    simp only [liftAdd, sub_add_cancel]

private abbrev shiftSecondOffset {σ : Type} {q₁ q₁' q₃ : ℕ} (d : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁'))
    (c : Box fun _ : σ => q₃) : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') :=
  (d.1, liftAdd d.2 c)

private theorem shiftSecondOffset_bijective {σ : Type} {q₁ q₁' q₃ : ℕ} (c : Box fun _ : σ => q₃) :
    Function.Bijective fun d : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') => shiftSecondOffset d c := by
  have hb := bijective_of_fixed_residues (Q := fun _ : σ => q₁') c
  refine ⟨fun d d' h => ?_, fun e => ?_⟩
  · simp only [shiftSecondOffset, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hb.1 h.2)
  · obtain ⟨u, hu⟩ := hb.2 e.2
    exact ⟨(e.1, u), Prod.ext rfl hu⟩

private theorem shiftSecond_bijective {σ : Type} {q q₂ q₃ : ℕ} (c : Box fun _ : σ => q₃) :
    Function.Bijective fun p : (Box fun _ : σ => q) × (Box fun _ : σ => q₂) => addToSecondBox p c := by
  have hb := bijective_of_fixed_residues (Q := fun _ : σ => q₂) c
  refine ⟨fun d d' h => ?_, fun e => ?_⟩
  · simp only [addToSecondBox, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hb.1 h.2)
  · obtain ⟨u, hu⟩ := hb.2 e.2
    exact ⟨(e.1, u), Prod.ext rfl hu⟩

private theorem approximationError_le_inv_sq {T τ S : ℝ} (hT : 2 ≤ T) (hTauLower : 0 ≤ τ) (hτ : τ ≤ (T ^ 9)⁻¹) (hS : S ≤ T)
    (hS0 : 0 ≤ S) : ZeroEstimates.hKBound6 τ S ≤ (T ^ 2)⁻¹ := by
  have hTPos4 : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  unfold ZeroEstimates.hKBound6
  have hTauPowLe : τ ^ ((3 : ℝ) / 4) ≤ (T ^ 6)⁻¹ := by
    have h1 : τ ^ ((3 : ℝ) / 4) ≤ ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hTauLower hτ (by norm_num)
    have h2 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ ((27 : ℝ) / 4))⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
      norm_num
    have hPowEq14 : T ^ (6 : ℝ) = T ^ (6 : ℕ) := by exact_mod_cast Real.rpow_natCast T 6
    have h3 : (T ^ ((27 : ℝ) / 4))⁻¹ ≤ (T ^ 6)⁻¹ := by
      apply inv_anti₀ (by positivity)
      rw [← hPowEq14]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    linarith
  have hTauSLe : τ * S ≤ (T ^ 8)⁻¹ := by
    calc τ * S ≤ (T ^ 9)⁻¹ * T := mul_le_mul hτ hS hS0 (by positivity)
      _ = (T ^ 8)⁻¹ := by field_simp
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  set u : ℝ := (T ^ 2)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hULeQuarter : u ≤ 1 / 4 := by
    rw [hu, inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have hPowEq14 : (T ^ 6)⁻¹ = u ^ 3 := by rw [hu, inv_pow, ← pow_mul]
  have hInvPowEq : (T ^ 8)⁻¹ = u ^ 4 := by rw [hu, inv_pow, ← pow_mul]
  rw [hPowEq14] at hTauPowLe
  rw [hInvPowEq] at hTauSLe
  nlinarith [pow_pos hu0 2, pow_pos hu0 3, pow_pos hu0 4]

private theorem combined_errors_le_lowDigitSum {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {const2 τ : ℝ}
    (hΛ : const2 ≤ sc.T ^ (1 / 100 : ℝ)) (hTauLower : 0 ≤ τ) (hτ : τ ≤ (sc.T ^ 9)⁻¹) {s : ℝ} (hs : 1 ≤ s) :
    2 * (const2 * ZeroEstimates.hKBound6 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) + PrimePowerApproximation.lowDigitSum sc 3) +
        (const2 + 20) * ZeroEstimates.hKBound6 τ (sc.T ^ (1 / 1000 : ℝ)) + (4 * PrimePowerApproximation.lowDigitSum sc 4 + PrimePowerApproximation.lowDigitSum sc 1) * s ≤
      PrimePowerApproximation.lowDigitSum sc 9 * s := by
  have hHundredLeT : (100 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 3)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have hElevenLeTPow : (11 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    rw [h2] at h1
    exact le_trans (by norm_num) h1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hRpowLeT : ∀ {x : ℝ}, x ≤ 1 → sc.T ^ x ≤ sc.T := fun hx => by
    simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT5 hx
  have hS : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := hRpowLeT (by norm_num)
  have hS0 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have hBoundAux := approximationError_le_inv_sq (by linarith) (by positivity) le_rfl hS hS0
  have hBound2 := approximationError_le_inv_sq (by linarith) hTauLower hτ hS hS0
  have hConstLeT : const2 ≤ sc.T := le_trans hΛ (hRpowLeT (by norm_num))
  have hInvPowErrorNonneg : (0 : ℝ) ≤ ZeroEstimates.hKBound6 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have hSqrtNonneg : (0 : ℝ) ≤ ZeroEstimates.hKBound6 τ (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have hTRatio : sc.T * (sc.T ^ 2)⁻¹ = sc.T⁻¹ := by field_simp
  have hA : const2 * ZeroEstimates.hKBound6 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T⁻¹ := by
    rw [← hTRatio]; exact mul_le_mul hConstLeT hBoundAux hInvPowErrorNonneg hTPos4.le
  have hB : (const2 + 20) * ZeroEstimates.hKBound6 τ (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * sc.T⁻¹ := by
    rw [← hTRatio, ← mul_assoc]; exact mul_le_mul (by linarith) hBound2 hSqrtNonneg (by linarith)
  have hLowDigitEq : ∀ k : ℕ, PrimePowerApproximation.lowDigitSum sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := fun _ => rfl
  have hLowDigitMono : ∀ k : ℕ, k ≤ 4 → PrimePowerApproximation.lowDigitSum sc k ≤ PrimePowerApproximation.lowDigitSum sc 4 := fun k hk => by
    rw [hLowDigitEq, hLowDigitEq]
    apply Real.rpow_le_rpow_of_exponent_le hOneLeT5
    apply neg_le_neg
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hInvTLe : sc.T⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
    rw [hLowDigitEq, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hElevenLe : 11 * PrimePowerApproximation.lowDigitSum sc 4 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    have hp : (11 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 4 - (1 / 3 : ℝ) ^ 9) :=
      le_trans hElevenLeTPow (Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num))
    rw [hLowDigitEq, hLowDigitEq]
    calc 11 * sc.T ^ (-((1 / 3 : ℝ) ^ 4)) ≤
          sc.T ^ ((1 / 3 : ℝ) ^ 4 - (1 / 3 : ℝ) ^ 9) * sc.T ^ (-((1 / 3 : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := by rw [← Real.rpow_add hTPos4]; ring_nf
  have he1 := hLowDigitMono 1 (by norm_num)
  have hAux2 := hLowDigitMono 3 (by norm_num)
  have he0 : (0 : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 1 := by rw [hLowDigitEq]; positivity
  have hLowDigitNonneg : (0 : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 3 := by rw [hLowDigitEq]; positivity
  have hInvTNonneg : (0 : ℝ) ≤ sc.T⁻¹ := by positivity
  have hs0 : (0 : ℝ) ≤ s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hs (add_nonneg (add_nonneg hInvTNonneg hLowDigitNonneg) hInvTNonneg)]

private theorem scale_bounds_of_stage_parameters {ce c : ℕ} (hce : 20 ≤ ce) (hc : 3000 ≤ c) {Θ B x : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ}
    {M : ℕ} (hS : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h) (hst : BandScaleBounds c Θ sc h η M) :
    PrimePowerApproximation.isAdmissible2 sc ∧ Θ ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Θ * (sc.T ^ 10)⁻¹ ≤ (sc.T ^ 9)⁻¹ ∧ 1 ≤ sc.T := by
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hst.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hHundredLeTheta
  have hThetaPowLe : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta hc) hst.pow_le
  have hThetaLeT : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneLeTheta (by norm_num)) hThetaPowLe
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans hOneLeTheta hThetaLeT
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hThetaLeRpow : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ := by linarith
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hTPos4.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (pow_le_pow_right₀ hOneLeTheta (by norm_num)) hThetaPowLe
  refine ⟨⟨?_, le_trans hst.hSymm hThetaLeRpow, ?_⟩, hThetaLeRpow, ?_, hOneLeT5⟩
  · calc (10 : ℝ) ^ 5000 ≤ (10 : ℝ) ^ 6000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (100 : ℝ) ^ 3000 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      _ ≤ Θ ^ 3000 := pow_le_pow_left₀ (by norm_num) hHundredLeTheta _
      _ ≤ sc.T := hThetaPowLe
  · rw [hS.eEq, Real.rpow_neg hTPos4.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 hce)
  · calc Θ * (sc.T ^ 10)⁻¹ ≤ sc.T * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hThetaLeT (by positivity)
      _ = (sc.T ^ 9)⁻¹ := by field_simp

theorem half_stack_approximation_bound (hH : BandApproximantExists) : ∃ (threshold3 : ℕ) (C : ℝ), ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → WeightSystem)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ Condition const2 em →
    ∀ Y : ProfileComparisonData w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2 em,
    ∀ ζ : ∀ α, CellStableFamily w sc q₃ ((b α).toBoundedStep h η), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le addToSecondBox (PrimePowerApproximation.thresholdLift (1 / 2) (fun _ : σ => q₂) Y.y) (StructuralData.smul (1 / 2) (StructuralData.stack fun α => (ζ α).toStructuralData))
        ((C * δ₁ + C * em + PrimePowerApproximation.lowDigitSum sc 9) * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨constH, hBound⟩ := SecondProfileWeights.exists_second_profile_weights hH
  obtain ⟨constM, hM⟩ := asymp_monotone_of_band_approximant hH
  refine ⟨max (max constH constM) 20, 3, fun ce hce => ?_⟩
  obtain ⟨coeffConst, hCoeffBound⟩ := hBound ce (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hce)
  obtain ⟨mBound, hcM⟩ := hM ce (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hce)
  refine ⟨max (max coeffConst mBound) 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ Condition const2 em H Y ζ hζ
  obtain ⟨hT, hThetaLeT, hTSpec, hOneLeT5⟩ :=
    scale_bounds_of_stage_parameters (le_trans (le_max_right _ _) hce) (le_trans (le_max_right _ _) hc) H.scale9 H.step
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.step.names hThetaLeT
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT5
  have hle : ∀ {u v : ℕ}, (u : ℝ) * sc.T ^ 10 ≤ v → (u : ℝ) ≤ v := fun h' =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen) h'
  have hQThreeLe : (q₃ : ℝ) ≤ q₁' := hle H.hQThreeScale
  have hQOnePrimeLe : (q₁' : ℝ) ≤ q₁ := hle H.hQOnePrimeScale
  have hQOneLe : (q₁ : ℝ) ≤ q := hle H.qBound2
  have hLogLe : ∀ (u : ℕ) [NeZero u], (u : ℝ) ≤ q → Real.log u ≤ sc.T ^ (1 / 1000 : ℝ) := fun u _ hu => by
    have hu0 : (0 : ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne u))
    exact le_trans (Real.log_le_log hu0 hu) (le_trans H.qCondition hThetaLeT)
  have hMain := hCoeffBound c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) Θ B x w sc h η σ q q₁ q₁' q₂ q₃
    a b m r k₀ D R o e U δ δ₁ Condition const2 em H
  have J₁ : ∀ α, w.VanishingWeights sc q₁ ((b α).toBoundedStep h η) := fun α =>
    (hMain α q₁ (le_trans hQThreeLe hQOnePrimeLe) hQOneLe).some
  have J₁' : ∀ α, w.VanishingWeights sc q₁' ((b α).toBoundedStep h η) := fun α =>
    (hMain α q₁' hQThreeLe (le_trans hQOnePrimeLe hQOneLe)).some
  have J₀ : ∀ α, w.VanishingWeights sc q ((b α).toBoundedStep h η) := fun α =>
    (hMain α q (le_trans hQThreeLe (le_trans hQOnePrimeLe hQOneLe)) le_rfl).some
  choose ζ₁ hZetaOneSpec hζ₁ using fun α => PrimePowerApproximation.exists_regular_of_approximant hT (hLogLe q₁ hQOneLe) (J₁ α)
  choose family4 hPointwiseEq hApproxFamily2 using fun α => PrimePowerApproximation.exists_regular_of_approximant hT (hLogLe q₁' (le_trans hQOnePrimeLe hQOneLe)) (J₁' α)
  have h1 := PrimePowerApproximation.le_thresholdLift (q := fun _ : σ => q) (q' := fun _ : σ => q₂) (q₁ := fun _ : σ => q₁)
    (q₁' := fun _ : σ => q₁') (1 / 2) Y.y _ (Y.upper ζ₁ hζ₁) Y.mod hT hσ (fun _ => H.qBound2)
    (fun _ => H.hQOnePrimeLeQTwo) (fun _ => H.hQOnePrimeScale)
  have hq4 : (q₁' : ℝ) * sc.T ^ 4 ≤ q₁ := le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hOneLeT5 (by norm_num)) (Nat.cast_nonneg _)) H.hQOnePrimeScale
  have h2 := TransferCertificate.le_of_close_right h1 (ScaledWeightStacking.thresholdLift_stack_controlled_approx (q := fun _ : σ => q₁)
    (q' := fun _ : σ => q₁') (Q := fun _ : σ => q) hT hσ ζ₁ family4 hζ₁ hApproxFamily2 (fun _ => hq4) (fun _ => H.qBound2)
    (fun _ => hLogLe q le_rfl) J₀ J₁ J₁')
  have hfc : ∀ α, Le (PrimePowerApproximation.addLiftedResidue q₁' q₃) (family4 α).toStructuralData (ζ α).toStructuralData (PrimePowerApproximation.lowDigitSum sc 1) := fun α => by
    rw [hPointwiseEq α]
    exact PrimePowerApproximation.le_regular_of_le (fun _ _ => le_rfl) (J₁' α) (J₁' α) H.hQOnePrimeScale (hLogLe q₁ hQOneLe) (J₁ α) (hζ α)
      H.hQThreeScale (hLogLe q₁' (le_trans hQOnePrimeLe hQOneLe)) hT
  have hpi : Le liftAdd (StructuralData.stack fun α => (family4 α).toStructuralData) (StructuralData.stack fun α => (ζ α).toStructuralData)
      (Real.sqrt (∑ _α : σ, PrimePowerApproximation.lowDigitSum sc 1 ^ 2)) := TransferCertificate.le_stack hfc
  have hEquiv := BalancedActionPullback.le_comap_of_equivariant (TransferCertificate.le_smul hpi (1 / 2))
    (snd_isBalanced (Φ := Box fun _ : σ => q₁)) (act' := shiftSecondOffset) shiftSecondOffset_bijective (fun _ _ => rfl)
  have hpz := BalancedActionPullback.le_reweight_top_of_invariant (w := w) (act := (shiftSecondOffset : _ → (Box fun _ : σ => q₃) → _)) shiftSecondOffset_bijective
    (1 / 2) (Prod.fst : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') → _) (fun _ _ => rfl)
  have hTransfer := TransferCertificate.add_le_two_pow hpz hEquiv
  have hBoxEq : StructuralData.box (StructuralData.scaledPartitionFamily (1 / 2)) (StructuralData.smul (1 / 2) (StructuralData.stack fun α => (family4 α).toStructuralData)) =
      TransferCertificate.add (reweight (1 / 2) Prod.fst (topPath : StructuralData w ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁'))))
        (comap2 Prod.snd snd_isBalanced (StructuralData.smul (1 / 2) (StructuralData.stack fun α => (family4 α).toStructuralData))) := by
    apply graded_family_ext2
    funext Z
    simp [StructuralData.box, StructuralData.pairValue3, TransferCertificate.add, StructuralData.addFamily, reweight, topPath, comap2, StructuralData.comap2, StructuralData.scaledPartitionFamily, StructuralData.smul]
  have hAddEq : TransferCertificate.add (topPath : StructuralData w (Box fun _ : σ => q₃)) (StructuralData.smul (1 / 2) (StructuralData.stack fun α => (ζ α).toStructuralData)) =
      StructuralData.smul (1 / 2) (StructuralData.stack fun α => (ζ α).toStructuralData) := by
    apply graded_family_ext2
    funext X
    simp [TransferCertificate.add, StructuralData.addFamily, topPath]
  rw [hAddEq, ← hBoxEq] at hTransfer
  have hMod := hcM c (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) Θ B x w sc h η σ q q₁ q₁' q₂ q₃
    a b m r k₀ D R o ν e U δ δ₁ Condition const2 em H Y
  have hQ1PrimePos : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁'))
  have hTPowTenPos : (0 : ℝ) < sc.T ^ 10 := by positivity
  have hTauLower : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * q₃ / q₁' := by positivity
  have hCardRatioLe : (Fintype.card σ : ℝ) * q₃ / q₁' ≤ (sc.T ^ 9)⁻¹ := by
    have h3 : (q₃ : ℝ) / q₁' ≤ (sc.T ^ 10)⁻¹ := by
      rw [div_le_iff₀ hQ1PrimePos]
      calc (q₃ : ℝ) = q₃ * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
        _ ≤ q₁' * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right H.hQThreeScale (inv_nonneg.mpr hTPowTenPos.le)
        _ = (sc.T ^ 10)⁻¹ * q₁' := mul_comm _ _
    calc (Fintype.card σ : ℝ) * q₃ / q₁' = (Fintype.card σ : ℝ) * ((q₃ : ℝ) / q₁') := mul_div_assoc _ _ _
      _ ≤ Θ * (sc.T ^ 10)⁻¹ :=
          mul_le_mul H.step.names h3 (by positivity) (le_trans (by norm_num) H.step.ge)
      _ ≤ _ := hTSpec
  have hτ1 : (Fintype.card σ : ℝ) * q₃ / q₁' ≤ 1 := le_trans hCardRatioLe (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT5))
  have hW := PairShiftWraparound.card_filtered_box_product_bound (σ := σ) q q₂ q₁ q₁' q₃ (by exact_mod_cast hQThreeLe)
  have h3 := TransferCertificate.le_compose_of_mostly_eq (act := PrimePowerApproximation.pairShift) (shiftSecondOffset := shiftSecondOffset) (combine3 := addToSecondBox) h2 hTransfer shiftSecond_bijective hTauLower hτ1
    (by convert hW) hMod
  refine TransferCertificate.le_mono_error2 h3 ?_
  have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ) := by
    have : (1 : ℝ) ≤ Fintype.card σ := by
      have := Fintype.card_pos_iff.mpr H.nonempty
      exact_mod_cast this
    exact Real.one_le_sqrt.mpr this
  have hLowDigitNonneg2 : (0 : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 1 := Real.rpow_nonneg (by linarith) _
  have hsq : Real.sqrt (∑ _α : σ, PrimePowerApproximation.lowDigitSum sc 1 ^ 2) = PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hLowDigitNonneg2,
      mul_comm]
  have htail := combined_errors_le_lowDigitSum hT H.hConstLe3 hTauLower hCardRatioLe hs1
  rw [hsq]
  rw [H.hBlockEq5]
  have hem := mul_le_mul_of_nonneg_left hs1 H.hEmNonneg
  have hd := mul_nonneg H.hDeltaNonneg3 (le_trans zero_le_one hs1)
  norm_num
  nlinarith [htail, hem, hd]

end ZetaTheory.DefectVanishesOn.HalfThresholdStage
