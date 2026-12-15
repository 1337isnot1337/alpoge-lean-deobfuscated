/- Reading edition
Shows that rescaling a box family by one fifth and multiplying by five preserves
comparison with modular approximations, with error 5e1 + 5e plus a ninth-level term.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.B.BaseGridBandAndWeightIdentities
public import P.Zeta.B.BandBlockWeightBasicProperties
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.G.GradedFamilyModulusContinuity
public import P.Zeta.C.CappedProfileValuationTransfer
public import P.Zeta.V.ValuationDominationOperations
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.M.ModulusChangeForCappedStacks
public import P.Zeta.R.RegularScalingApprox
public import P.Zeta.R.RegularFamilyUniqueness
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.P.ProfileTransportAndStackedErrors
public import P.Zeta.B.BoundedProfileApproximants
public import P.Zeta.A.AuxiliaryErrorEstimates

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.RescaledBox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter ZetaTheory.Base

set_option maxHeartbeats 800000 in
theorem projected_shift_le_scaled_partition (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N],
    WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : CoordIndex2 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      HasUniformPathApproximation y R' D o → AsympMonotone y S Λ e →
      UniformStackApproximation sc (fun α : CoordIndex2 κ m => (fifthBandBlockWeight η m α.2).toBoundedStep h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc W ((tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η), (∀ α, CellApproximationBounds (ζ α)) →
        Le liftAdd y (StructuralData.stack fun α => (ζ α).toStructuralData) e₁) →
      ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc W ((extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η), (∀ α, CellApproximationBounds (ζ α)) →
        Le liftAdd (StructuralData.smul 5 (changeModulus (1 / 5) (fun _ : CoordIndex2 κ m => W) y)) (StructuralData.stack fun α => (ζ α).toStructuralData) (5 * e₁ + 5 * e + lowDigitSum sc 9) := by
  obtain ⟨baseThreshold, hC⟩ := ProfileApproximants.band_profile_approx_exist hH
  refine ⟨baseThreshold, fun ce hce => ?_⟩
  obtain ⟨cS, c₁, hSup⟩ := hC ce hce
  refine ⟨cS + 30, c₁ + cS + 3000, fun C c hCLower hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hSt W _ hWBound hWAux y R' D o U δ e₁ S Λ e hYParam hRPrimeParam hDParam hUParam _ho hDeltaBound13 hScaleParam
    hInj24 hLambdaLower3 hΛ hS hLambdaBound2 hSBound4 hScaleEstimate5 hLiftComparison hAuxEstimate hle ζ hZeta9
  classical
  have hT := hSt.prime_power_scale_of_bounds
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : 0 < sc.T := by linarith
  have hHundredLeTheta : 100 ≤ Θ := hSt.theta_ge_hundred
  have hThetaNonneg : 0 ≤ Θ := by linarith
  have hThetaCubeLeThousandthRoot : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 3) ^ 1000 ≤ sc.T := by
      rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hSt.hThetaPowBound
    simpa using AuxEstimates2.le_rpow_inv_of_pow_le2 (pow_nonneg hThetaNonneg 3) hTPos.le (N := 1000) (by norm_num) h1
  set X := sc.T ^ (1 / 1000 : ℝ) with hX
  have hXNonneg : 0 ≤ X := Real.rpow_nonneg hTPos.le _
  have hThetaLeCube : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hThetaSqLeCube : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hThetaLeX : Θ ≤ X := by linarith
  have hHundredLeX : 100 ≤ X := by linarith
  have hXMulXLeT : X * X ≤ sc.T := by
    rw [hX, ← Real.rpow_add hTPos]
    calc sc.T ^ ((1 / 1000 : ℝ) + 1 / 1000) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hXLeQuarterT : X ≤ sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right hHundredLeX hXNonneg
    linarith
  have hThetaLeQuarterT : Θ ≤ sc.T / 4 := by linarith
  have hLogTLeTheta : Real.log sc.T ≤ Θ := by
    have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT) hSt.scale9.hPowLeH
    have h2 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hTPos (le_mul_of_one_le_left hTPos.le hOneLeH)
    linarith [hSt.hLogHTLeTheta]
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hε0 : 0 < ε := hSt.ε_pos
  have hWPos : (0 : ℝ) < W := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne W)
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
  have hTenPowPos : (0 : ℝ) < sc.T ^ 10 := pow_pos hTPos 10
  have hWLeN2 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right hWPos.le hOneLeTPowTen) hWBound
  have hLogWLeTheta : Real.log W ≤ Θ := le_trans (Real.log_le_log hWPos hWLeN2) hSt.hNLeTwoTheta
  have hLogWLe2 : Real.log W ≤ sc.T / 4 := by linarith
  have hσ : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ X := by
    have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by simp [CoordIndex2]
    rw [hcard]
    have hm1 : (m : ℝ) + 1 ≤ Θ * Θ := by
      have := mul_le_mul_of_nonneg_right hHundredLeTheta hThetaNonneg
      linarith [hSt.hmLeTheta2]
    have := mul_le_mul hSt.hKappaLeTheta hm1 (by positivity) hThetaNonneg
    linarith
  have hs : Real.sqrt (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ X := by
    calc Real.sqrt (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ X by linarith) hXNonneg
          linarith)
      _ = X := Real.sqrt_sq hXNonneg
  have hOneLeSixteenDivEps : (1 : ℝ) ≤ 16 / ε := by rw [le_div_iff₀ hε0]; linarith [hSt.epsBound]
  have hM1 : (1 : ℝ) ≤ (16 / ε) ^ m * sc.T ^ cS := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeSixteenDivEps) (one_le_pow₀ hOneLeT)
  have hSixteenDivEpsPowNonneg : (0 : ℝ) ≤ (16 / ε) ^ m := pow_nonneg (by linarith) _
  have hWLower : (16 / ε) ^ m * sc.T ^ cS ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by omega)) hSixteenDivEpsPowNonneg) hWAux
  have hsplit : sc.T ^ c = sc.T ^ cS * sc.T ^ 10 * sc.T ^ (c - cS - 10) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hTLeRemainingPow : sc.T ≤ sc.T ^ (c - cS - 10) := le_self_pow₀ hOneLeT (by omega)
  have hTwoLeT : (2 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hScaledPowLeWDivTenth : 2 * ((16 / ε) ^ m * sc.T ^ cS) ≤ (W : ℝ) / sc.T ^ 10 := by
    rw [le_div_iff₀ hTenPowPos]
    have hn : 0 ≤ (16 / ε) ^ m * sc.T ^ cS * sc.T ^ 10 :=
      mul_nonneg (mul_nonneg hSixteenDivEpsPowNonneg (pow_nonneg hTPos.le _)) hTenPowPos.le
    have := mul_le_mul_of_nonneg_left (le_trans hTwoLeT hTLeRemainingPow) hn
    calc 2 * ((16 / ε) ^ m * sc.T ^ cS) * sc.T ^ 10
        ≤ (16 / ε) ^ m * (sc.T ^ cS * sc.T ^ 10 * sc.T ^ (c - cS - 10)) := by linarith
      _ = (16 / ε) ^ m * sc.T ^ c := by rw [hsplit]
      _ ≤ W := hWAux
  set W₁ := ⌊(W : ℝ) / sc.T ^ 10⌋₊ with hW₁
  have hWOneLower : (16 / ε) ^ m * sc.T ^ cS ≤ W₁ := by
    have := Nat.sub_one_lt_floor ((W : ℝ) / sc.T ^ 10)
    linarith
  have hWOnePos : 0 < W₁ := by
    have : (0 : ℝ) < W₁ := by linarith
    exact_mod_cast this
  have : NeZero W₁ := ⟨hWOnePos.ne'⟩
  have hWOneMulTTenLe : (W₁ : ℝ) * sc.T ^ 10 ≤ W := by
    have := Nat.floor_le (div_nonneg hWPos.le hTenPowPos.le)
    rwa [le_div_iff₀ hTenPowPos] at this
  have hWOneLeW : (W₁ : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen) hWOneMulTTenLe
  have hLogWOneLe : Real.log W₁ ≤ sc.T / 4 := le_trans (Real.log_le_log (by exact_mod_cast hWOnePos) hWOneLeW) hLogWLe2
  have hWOneMulTFourLe : (W₁ : ℝ) * sc.T ^ 4 ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by norm_num)) (Nat.cast_nonneg _)) hWOneMulTTenLe
  set lo : ℝ := ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T with hlo
  have hCSNonneg : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have hLoLeScaledTheta : lo ≤ (cS + 3) * Θ := by
    have h3 : (cS : ℝ) * Real.log sc.T ≤ cS * Θ := mul_le_mul_of_nonneg_left hLogTLeTheta hCSNonneg
    have h1 := hSt.hNLogYLeTheta
    have h2 := hSt.hLogYLeTheta
    rw [hlo]
    linarith
  have hCSAddThirtyLeTheta : (cS : ℝ) + 30 ≤ Θ := by
    have h1 := hSt.hThetaLower3
    have h2 : ((cS + 30 : ℕ) : ℝ) ≤ C := by exact_mod_cast hCLower
    push_cast at h2
    linarith
  have hLogWNonneg : 0 ≤ Real.log (W : ℝ) := Real.log_natCast_nonneg W
  obtain ⟨Q, hQPos, hLogQLower, hLogQUpper⟩ :=
    AuxEstimates2.exists_nat_log_between3 (max (max lo (Real.log W + 10 * Real.log sc.T)) 0) (le_max_right _ _)
  have : NeZero Q := ⟨hQPos.ne'⟩
  have hQRealPos : (0 : ℝ) < Q := by exact_mod_cast hQPos
  have hLoLeLogQ : lo ≤ Real.log Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLogQLower
  have hLogSumLeLogQ : Real.log W + 10 * Real.log sc.T ≤ Real.log Q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLogQLower
  have hWMulTTenthLeQ : (W : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [← Real.log_le_log_iff (mul_pos hWPos hTenPowPos) hQRealPos, Real.log_mul hWPos.ne' hTenPowPos.ne', Real.log_pow]
    push_cast
    linarith
  have hCSThetaNonneg : 0 ≤ (cS : ℝ) * Θ := mul_nonneg hCSNonneg hThetaNonneg
  have hScaledThetaLeThetaSq : ((cS : ℝ) + 30) * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hCSAddThirtyLeTheta hThetaNonneg
  have hA : max (max lo (Real.log W + 10 * Real.log sc.T)) 0 ≤ (cS + 14) * Θ := by
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have hLogQLeX : Real.log Q ≤ X := by linarith
  have hLogQLe9 : Real.log Q ≤ sc.T / 4 := le_trans hLogQLeX hXLeQuarterT
  have hLogQNonneg : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  obtain ⟨Q₂, hQTwoPos, hLogQTwoLower, hLogQTwoUpper⟩ :=
    AuxEstimates2.exists_nat_log_between3 (Real.log Q + 10 * Real.log sc.T) (add_nonneg hLogQNonneg (mul_nonneg (by norm_num) hLogTNonneg))
  have : NeZero Q₂ := ⟨hQTwoPos.ne'⟩
  have hQTwoRealPos : (0 : ℝ) < Q₂ := by exact_mod_cast hQTwoPos
  have hQMulTTenthLeQTwo : (Q : ℝ) * sc.T ^ 10 ≤ Q₂ := by
    rw [← Real.log_le_log_iff (mul_pos hQRealPos hTenPowPos) hQTwoRealPos, Real.log_mul hQRealPos.ne' hTenPowPos.ne', Real.log_pow]
    push_cast
    linarith
  have hLogQTwoLeX : Real.log Q₂ ≤ X := by linarith
  have hLoLeLogQTwo : lo ≤ Real.log Q₂ := by linarith
  have hLogQTwoLeQuarter : Real.log Q₂ ≤ sc.T / 4 := le_trans hLogQTwoLeX hXLeQuarterT
  have supp : ∀ (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → (∀ t, t ≤ 1 → f t ≤ 1) → ∀ (α : CoordIndex2 κ m)
      (b : ℕ → ℝ → ℝ≥0), b = (fun j μ => f ((tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η j μ)) →
      (∀ (Q' : ℕ) [NeZero Q'], lo ≤ Real.log Q' → Real.log Q' ≤ sc.T / 4 → Nonempty (w.VanishingWeights sc Q' b)) ∧
      ∀ (q : ℕ) [NeZero q], (16 / ε) ^ m * sc.T ^ cS ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ' : CellStableFamily w sc q b, CellApproximationBounds ζ' := by
    intro f hFZero hmono hFLeOne α b hb
    subst hb
    have hP := hSup C c (by omega) B x w sc h η ε Θ m κ kl logTwoSteps N R hSt _
      (ZetaTheory.DefectVanishesOn.RescaledModulusStage.ProfileTransport.within_bounds_map_of_monotone2 (AuxEstimates2.coarse_profile_within_bounds kl logTwoSteps m α.2) f hFZero hmono hFLeOne)
    rw [ZetaTheory.DefectVanishesOn.RescaledModulusStage.ProfileTransport.to_bounded_step_map _ f hFZero] at hP
    exact hP
  have hMulLeftMono : ∀ {a b : ℝ≥0}, a ≤ b → ∀ c : ℝ≥0, c * a ≤ c * b := fun h c => mul_le_mul_of_nonneg_left h zero_le
  have hHalfMulOneLeOne : (1 / 2 : ℝ≥0) * 1 ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have hHalfMulTwoLeOne : (1 / 2 : ℝ≥0) * (1 + 1) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have hFiveMulFifthLeOne : (5 : ℝ≥0) * (1 / 5) ≤ 1 := le_of_eq (mul_one_div_cancel (by norm_num))
  have hHalfFifthSumLeOne : (1 / 2 : ℝ≥0) * (1 / 5 + 5 * (1 / 5)) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have hSuppId := fun α : CoordIndex2 κ m => supp (fun t => t) rfl monotone_id (fun t ht => ht) α
    ((tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η) rfl
  have hMinSupp := fun α : CoordIndex2 κ m => supp (fun t => min t (1 / 5)) (by simp) (fun a b hab => min_le_min_right _ hab)
    (fun t ht => (min_le_left _ _).trans ht) α (fun m' μ => min ((tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η m' μ) (1 / 5)) rfl
  have hSubSupp := fun α : CoordIndex2 κ m => supp (fun t => t - 1 / 5) (by simp) (fun a b hab => tsub_le_tsub_right hab _)
    (fun t ht => tsub_le_self.trans ht) α (fun m' μ => (tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η m' μ - 1 / 5) rfl
  have hHalfSupp := fun α : CoordIndex2 κ m => supp (fun t => 1 / 2 * t) (by simp) (fun a b hab => hMulLeftMono hab _)
    (fun t ht => le_trans (hMulLeftMono ht _) hHalfMulOneLeOne) α ((1 / 2 : ℝ≥0) • (tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η)
    (by funext j μ; rfl)
  have hSuppAvgMin := fun α : CoordIndex2 κ m => supp (fun t => 1 / 2 * (t + min t (1 / 5))) (by simp)
    (fun a b hab => hMulLeftMono (add_le_add hab (min_le_min_right _ hab)) _)
    (fun t ht => le_trans (hMulLeftMono (add_le_add ht ((min_le_left _ _).trans ht)) _) hHalfMulTwoLeOne) α
    ((1 / 2 : ℝ≥0) • ((tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η +
      fun m' μ => min ((tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η m' μ) (1 / 5))) (by funext j μ; rfl)
  have hSuppAvgSub := fun α : CoordIndex2 κ m => supp (fun t => 1 / 2 * (t + (t - 1 / 5))) (by simp)
    (fun a b hab => hMulLeftMono (add_le_add hab (tsub_le_tsub_right hab _)) _)
    (fun t ht => le_trans (hMulLeftMono (add_le_add ht (tsub_le_self.trans ht)) _) hHalfMulTwoLeOne) α
    ((1 / 2 : ℝ≥0) • ((tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η +
      fun m' μ => (tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η m' μ - 1 / 5)) (by funext j μ; rfl)
  have hSuppFiveMin := fun α : CoordIndex2 κ m => supp (fun t => 5 * min t (1 / 5)) (by simp)
    (fun a b hab => hMulLeftMono (min_le_min_right _ hab) _)
    (fun t _ => le_trans (hMulLeftMono (min_le_right _ _) _) hFiveMulFifthLeOne) α
    ((5 : ℝ≥0) • fun m' μ => min ((tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η m' μ) (1 / 5)) (by funext j μ; rfl)
  have hMixSupp := fun α : CoordIndex2 κ m => supp (fun t => 1 / 2 * (min t (1 / 5) + 5 * min t (1 / 5))) (by simp)
    (fun a b hab => hMulLeftMono (add_le_add (min_le_min_right _ hab)
      (hMulLeftMono (min_le_min_right _ hab) _)) _)
    (fun t _ => le_trans (hMulLeftMono (add_le_add (min_le_right _ _)
      (hMulLeftMono (min_le_right _ _) _)) _) hHalfFifthSumLeOne) α
    ((1 / 2 : ℝ≥0) • ((fun m' μ => min ((tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η m' μ) (1 / 5)) +
      (5 : ℝ≥0) • fun m' μ => min ((tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η m' μ) (1 / 5))) (by funext j μ; rfl)
  choose choiceFamily hApproxValid using fun α : CoordIndex2 κ m => (hSuppId α).2 W hWLower hLogWLe2
  choose hLower7 hLowerApprox2 using fun α : CoordIndex2 κ m => (hMinSupp α).2 W hWLower hLogWLe2
  choose upperFamily hRangeAux3 using fun α : CoordIndex2 κ m => (hSubSupp α).2 W₁ hWOneLower hLogWOneLe
  choose residualFamily hResidualFamily using fun α : CoordIndex2 κ m => (hSubSupp α).2 W hWLower hLogWLe2
  choose hFamilyLeft hFamilyBound4 using fun α : CoordIndex2 κ m => (hHalfSupp α).2 W hWLower hLogWLe2
  choose hFamilyRight hFamilyBoundAux using fun α : CoordIndex2 κ m => (hSuppAvgMin α).2 W hWLower hLogWLe2
  choose hFamilyAux3 hFamilyProps using fun α : CoordIndex2 κ m => (hSuppAvgSub α).2 W hWLower hLogWLe2
  choose rootLift hRootApprox using fun α : CoordIndex2 κ m => (hMixSupp α).2 W hWLower hLogWLe2
  choose hValidRoot hRootSpec using fun α : CoordIndex2 κ m => (hSuppFiveMin α).2 W hWLower hLogWLe2
  have hInvTLeFifth : (sc.T)⁻¹ ≤ ((1 / 5 : ℝ≥0) : ℝ) := by
    have h5 : ((1 / 5 : ℝ≥0) : ℝ) = 5⁻¹ := by norm_num
    rw [h5]
    exact inv_anti₀ (by norm_num) (by linarith [sc.hundred_le_T])
  have hθ : (1 / 5 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have h1 : Le liftAdd y (StructuralData.stack fun α => (choiceFamily α).toStructuralData) e₁ := hle choiceFamily hApproxValid
  have h2 := PrimePowerApproximation.le_changeModulus (q' := fun _ : CoordIndex2 κ m => W) (q₁' := fun _ : CoordIndex2 κ m => W₁) (1 / 5) y
    (StructuralData.stack fun α => (choiceFamily α).toStructuralData) h1 hLiftComparison hT hσ (fun _ => hWBound) (fun _ => hWOneMulTTenLe) (fun _ => hWOneMulTTenLe)
  have h3 := PrimePowerApproximation.controlled_approx_change_modulus_stack (q := fun _ : CoordIndex2 κ m => W) (q' := fun _ : CoordIndex2 κ m => W₁) (Q := fun _ : CoordIndex2 κ m => Q)
    (a := fun α => (tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η) (θ := 1 / 5) hInvTLeFifth hθ hT hσ choiceFamily hLower7 upperFamily residualFamily hApproxValid hLowerApprox2 hRangeAux3 hResidualFamily
    hFamilyLeft hFamilyRight hFamilyAux3 hFamilyBound4 hFamilyBoundAux hFamilyProps (fun _ => hWOneMulTFourLe) (fun _ => hWMulTTenthLeQ) (fun _ => hLogQLeX)
    (fun α => ⟨(hSuppId α).1 Q hLoLeLogQ hLogQLe9, (hMinSupp α).1 Q hLoLeLogQ hLogQLe9, (hSubSupp α).1 Q hLoLeLogQ hLogQLe9⟩)
    (fun α => ⟨(hHalfSupp α).1 Q hLoLeLogQ hLogQLe9, (hSuppAvgMin α).1 Q hLoLeLogQ hLogQLe9, (hSuppAvgSub α).1 Q hLoLeLogQ hLogQLe9⟩)
    (fun _ => Q₂) (fun _ => hQMulTTenthLeQTwo) (fun _ => hLogQTwoLeX) (fun α => (hMinSupp α).1 Q₂ hLoLeLogQTwo hLogQTwoLeQuarter)
  have h4 := TransferCertificate.le_of_close_right h2 h3
  have h5 := TransferCertificate.le_smul h4 5
  have hScaledStackRel : ControlledApprox (StructuralData.smul 5 (StructuralData.stack fun α => (hLower7 α).toStructuralData)) (StructuralData.stack fun α => (hValidRoot α).toStructuralData)
      (Real.sqrt (∑ _α : CoordIndex2 κ m, ((1 + ((5 : ℝ≥0) : ℝ)) * lowDigitSum sc 2) ^ 2)) :=
    ZetaTheory.DefectVanishesOn.RescaledModulusStage.ProfileTransport.controlledApprox_smul_stack 5 fun α =>
      PrimePowerApproximation.smul_regular_approx 5 hWMulTTenthLeQ hLogQLeX hT ((hMinSupp α).1 Q hLoLeLogQ hLogQLe9).some ((hSuppFiveMin α).1 Q hLoLeLogQ hLogQLe9).some
        ((hMixSupp α).1 Q hLoLeLogQ hLogQLe9).some (hRootApprox α) (hLowerApprox2 α) (hRootSpec α)
  have h7 := TransferCertificate.le_of_close_right h5 hScaledStackRel
  have hStepEq6 : ∀ α : CoordIndex2 κ m, (extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η =
      (5 : ℝ≥0) • fun m' μ => min ((tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η m' μ) (1 / 5) := by
    intro α
    funext j μ
    show WeightSystem.toBoundedStep _ h η j μ = 5 * min (WeightSystem.toBoundedStep _ h η j μ) (1 / 5)
    unfold WeightSystem.toBoundedStep
    split_ifs
    · rw [AuxEstimates2.five_mul_min_fifth, (tieredRampWeight_rel_blockVector kl logTwoSteps hSt.m_pos hSt.hKTwoEq α.2 j _).2]
    · simp
  have key : ∀ (b : CoordIndex2 κ m → ℕ → ℝ → ℝ≥0),
      (∀ α, b α = (5 : ℝ≥0) • fun m' μ => min ((tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η m' μ) (1 / 5)) →
      ∀ hValidT : ∀ α, CellStableFamily w sc W (b α),
      Le liftAdd (StructuralData.smul 5 (changeModulus (1 / 5) (fun _ : CoordIndex2 κ m => W) y)) (StructuralData.stack fun α => (hValidT α).toStructuralData)
        (5 * e₁ + 5 * e + lowDigitSum sc 9) := by
    intro b hb hValidT
    obtain rfl : b = fun α => (5 : ℝ≥0) • fun m' μ => min ((tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η m' μ) (1 / 5) :=
      funext hb
    have hStackRel : ControlledApprox (StructuralData.stack fun α => (hValidRoot α).toStructuralData) (StructuralData.stack fun α => (hValidT α).toStructuralData)
        (Real.sqrt (∑ _α : CoordIndex2 κ m, (2 / sc.T) ^ 2)) :=
      ControlledApprox.stack fun α => PrimePowerApproximation.regular_families_close hWMulTTenthLeQ hLogQLeX ((hSuppFiveMin α).1 Q hLoLeLogQ hLogQLe9).some (hValidRoot α) (hValidT α)
    have hCombinedRel := TransferCertificate.le_of_close_right h7 hStackRel
    refine TransferCertificate.le_mono_error2 hCombinedRel ?_
    have hScaleTwoNonneg : 0 ≤ lowDigitSum sc 2 := Real.rpow_nonneg hTPos.le _
    rw [ZetaTheory.DefectVanishesOn.RescaledModulusStage.ProfileTransport.sqrt_sum_const_sq (mul_nonneg (by positivity) hScaleTwoNonneg),
      ZetaTheory.DefectVanishesOn.RescaledModulusStage.ProfileTransport.sqrt_sum_const_sq (div_nonneg (by norm_num) hTPos.le)]
    have hr := AuxEstimates2.error_terms_le_T_pow hOneLeT hHundredLeX (Real.sqrt_nonneg _) hs hΛ hS
    have hFiveCastEq : ((5 : ℝ≥0) : ℝ) = 5 := by norm_num
    rw [hFiveCastEq]
    unfold lowDigitSum
    linarith
  exact key _ hStepEq6 ζ

end ZetaTheory.Base.RescaledBox
