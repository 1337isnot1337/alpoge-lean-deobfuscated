/- Reading edition
Asserts existence of constants such that, under scale and coefficient bounds on injective
grid encodings, the truncated power span family is asymptotically monotone.
-/

module
public import P.Zeta.D.DigitLiftConstantExistence
public import P.Zeta.C.CocycleTransferBounds
public import P.Zeta.B.BoundedHeightApproximation
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.E.ErrorBudgetSimplification

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem exists_consts_truncated_span_asymp : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {ε Θ : ℝ} {κ m k N modulus_eq_step_mul_succ2 q' : ℕ} [NeZero N] [NeZero modulus_eq_step_mul_succ2] [NeZero q']
      {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {targetEquations : Finset (CoordIndex2 κ k → ℤ)} {ϖ : ℝ≥0} {R i₀ kl logTwoSteps : ℕ} {δ : ℝ},
    ScaleConditions2 c sc g → PrimePowerApproximation.isAdmissible2 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (gridLiftInt 𝓔 N) →
    (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ k → k < m → Function.Injective (gridLiftInt targetEquations modulus_eq_step_mul_succ2) → targetEquations.Nonempty →
    (∀ x α, |(gridLiftInt targetEquations modulus_eq_step_mul_succ2 x α : ℝ)| ≤ modulus_eq_step_mul_succ2 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) →
    (modulus_eq_step_mul_succ2 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N → (q' : ℝ) * sc.T ^ c ≤ modulus_eq_step_mul_succ2 →
    TransferCertificate.AsympMonotone (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (PrimePowerApproximation.lowDigitSum sc 7) →
    TransferCertificate.ControlledApprox (simplexFamily (w := w) targetEquations modulus_eq_step_mul_succ2 ϖ R) (TransferCertificate.reweight (5 * k : ℝ≥0) id (truncatedSimplexFamily targetEquations modulus_eq_step_mul_succ2 ϖ R)) (PrimePowerApproximation.lowDigitSum sc 6) → 0 ≤ δ →
    ∀ ζ : ∀ β : CoordIndex2 κ k, CellStableFamily w sc q' (windowIndicatorSum g i₀ kl logTwoSteps β), (∀ β, PrimePowerApproximation.CellApproximationBounds (ζ β)) →
    Le (residualShiftAct (𝓔 := targetEquations) (N₁ := q')) (truncatedSimplexFamily (w := w) targetEquations modulus_eq_step_mul_succ2 ϖ R)
      (StructuralData.smul (5 * k : ℝ≥0) (StructuralData.stack fun β => (ζ β).toStructuralData)) δ →
    Le (translate5 (k := k) 𝓔 N (N₁ := q')) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R)
      (TransferCertificate.add (StructuralData.scaledPartitionFamily ((m - k : ℕ) : ℝ≥0)) (StructuralData.smul ((4 * m + k : ℕ) : ℝ≥0) (StructuralData.stack fun β => (ζ β).toStructuralData)))
      (C₁ * (δ + (m + 1) * PrimePowerApproximation.lowDigitSum sc 7)) := by
  obtain ⟨Co, hCoSpec⟩ := BlockIndex3.exists_const_digit_lift_approx
  refine ⟨3 * Co + 108, 12, ?_⟩
  intro C c hC hc w sc g ε Θ κ m k N modulus_eq_step_mul_succ2 q' _ _ _ 𝓔 targetEquations ϖ R i₀ kl logTwoSteps δ hBalance hScaleOk hε hκ hMLeTheta hKappaLe2 hΘ hThetaLowerAux hThetaPow hϖ
    hVarpiPos3 hRDivVarpiBound hinj hBound35 hLogNLe3 hTPowLeQPow hThetaLeT hOneLe29 hkm2 hTargetDist hNonzero hPartitionAux3 hNLeK hq' hLiftComparison hControlledApprox hδ ζ hζ hle
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTLower4 : (62500 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (62500 : ℝ) ≤ 10 ^ 5) (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hScaleOk.1)
  have hOneLeC : 1 ≤ C := by omega
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hm1 : 1 ≤ m := by omega
  have hOneLeMReal : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm2.le
  have hKLeTheta : (k : ℝ) ≤ Θ := hkm'.trans hMLeTheta
  have hOneLeKappa : (1 : ℝ) ≤ κ := by
    have : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hOneLeIteratedBound : (1 : ℝ) ≤ modulus_eq_step_mul_succ2 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne modulus_eq_step_mul_succ2)
  have hOneLeC3 : (1 : ℝ) ≤ C := by exact_mod_cast hOneLeC
  have hThetaThousandLeT : Θ ^ 1000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta (by omega)) hThetaLeT
  have hThetaLeTRoot : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := BoundedHeightApprox.le_rpow_inv_thousand_of_pow_le (by linarith) hThetaThousandLeT
  have hThetaPowCLeTRoot : Θ ^ C ≤ sc.T ^ (1 / 1000 : ℝ) :=
    BoundedHeightApprox.le_rpow_inv_thousand_of_pow_le (by positivity) (by rw [← pow_mul, mul_comm]; exact hThetaLeT)
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta (by norm_num)) hThetaThousandLeT
  have hThetaCubeLe : Θ ^ 3 ≤ Θ ^ C := pow_le_pow_right₀ hOneLeTheta (by omega)
  have hThetaElevenLe : Θ ^ 11 ≤ Θ ^ C := pow_le_pow_right₀ hOneLeTheta (by omega)
  have hLogTLeTheta2 : Real.log sc.T ≤ Θ := by
    have hPowLeExp : sc.T ≤ sc.T ^ c := le_self_pow₀ hOneLeT (by omega)
    exact (Real.log_le_log hTPos (hPowLeExp.trans hTPowLeQPow)).trans hLogNLe3
  have hLowDigitSixPos : 0 < PrimePowerApproximation.lowDigitSum sc 6 := Real.rpow_pos_of_pos hTPos _
  have hLowDigitSixLeOne : PrimePowerApproximation.lowDigitSum sc 6 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
  have hlo : Real.log (PrimePowerApproximation.lowDigitSum sc 6)⁻¹ ≤ Θ := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [Real.log_inv, Real.log_rpow hTPos]
    have : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
    linarith
  have hDigitSumMono3 : PrimePowerApproximation.lowDigitSum sc 6 ≤ PrimePowerApproximation.lowDigitSum sc 7 := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hLowDigitSevenNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 7 := (Real.rpow_pos_of_pos hTPos _).le
  have hTPowLeBeta : sc.T ^ c ≤ g.β := hBalance.2.2.2.1
  have hVarpiCastPos : 0 < (ϖ : ℝ) := by rw [hϖ]; have := g.betaPos; positivity
  have hTwoFifthsTLeVarpi : 2 / 5 * sc.T ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have he : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.etaPos; positivity)
    have hPowLeExp : sc.T ≤ sc.T ^ c := le_self_pow₀ hOneLeT (by omega)
    have hBetaPos := g.betaPos
    have : sc.T ≤ g.β * Real.exp (i₀ * g.η) := hPowLeExp.trans (hTPowLeBeta.trans (le_mul_of_one_le_right hBetaPos.le he))
    linarith
  have hThetaPowLeDiv : Θ ^ C ≤ (R : ℝ) / ϖ := by rw [le_div_iff₀ hVarpiCastPos, mul_comm]; exact hVarpiPos3
  have hHundredDivVarpiLe : 100 / (ϖ : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
    have h1 : 100 / (ϖ : ℝ) ≤ 250 / sc.T := by rw [div_le_div_iff₀ hVarpiCastPos hTPos]; linarith
    exact h1.trans (BoundedHeightApprox.lowDigitSum_six_ge_of_large sc hTLower4)
  have hIteratedBoundLeN : (modulus_eq_step_mul_succ2 : ℝ) ≤ N := by
    have hP1 : 1 ≤ (C : ℝ) ^ k := one_le_pow₀ hOneLeC3
    have hP2 : 1 ≤ ((κ : ℝ) * k) ^ C :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeKappa (by exact_mod_cast hOneLe29))
    have hOneLeTFour : 1 ≤ sc.T ^ 4 := one_le_pow₀ hOneLeT
    calc (modulus_eq_step_mul_succ2 : ℝ) ≤ modulus_eq_step_mul_succ2 * (C : ℝ) ^ k := le_mul_of_one_le_right (by positivity) hP1
      _ ≤ modulus_eq_step_mul_succ2 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C := le_mul_of_one_le_right (by positivity) hP2
      _ ≤ modulus_eq_step_mul_succ2 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 := le_mul_of_one_le_right (by positivity) hOneLeTFour
      _ ≤ N := hNLeK
  have hLogNPrimeLe : Real.log modulus_eq_step_mul_succ2 ≤ Θ := (Real.log_le_log (by linarith) hIteratedBoundLeN).trans hLogNLe3
  obtain ⟨hThetaEstimate, hNLogEstimate⟩ := BoundedHeightApprox.coeff_bound_log_le (A := (N : ℝ)) (κ := (κ : ℝ)) (j := m) (C := C) hΘ hN1 hLogNLe3
    hOneLeC hThetaLowerAux hOneLeKappa hKappaLe2 hm1 hMLeTheta
  obtain ⟨hNPrimeEstimate, hNPrimeLogEstimate⟩ := BoundedHeightApprox.coeff_bound_log_le (A := (modulus_eq_step_mul_succ2 : ℝ)) (κ := (κ : ℝ)) (j := k) (C := C) hΘ hOneLeIteratedBound hLogNPrimeLe
    hOneLeC hThetaLowerAux hOneLeKappa hKappaLe2 hOneLe29 hKLeTheta
  have hHundredThetaLeSq : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ (by linarith)
  have hThetaMulSucc : Θ * (Θ + 1) = Θ ^ 2 + Θ := by ring
  have hKappaMulMSuccLe : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2 := by
    have := mul_le_mul hKappaLe2 (by linarith : (m : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    linarith
  have hKappaMulKSuccLe : (κ : ℝ) * (k + 1) ≤ 2 * Θ ^ 2 := by
    have := mul_le_mul hKappaLe2 (by linarith : (k : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    linarith
  have hWeightLeFour : ∀ v : IntegralProjectivePoint, ((nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := fun v => by cases v <;> norm_num [nodeWeight]
  have hLogInvLowDigitLeSq : Real.log (PrimePowerApproximation.lowDigitSum sc 6)⁻¹ ≤ Θ ^ 2 := hlo.trans (by linarith)
  have hWittShiftedM : ∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (filterFamily (w := w) m v (gridLiftInt 𝓔 N))) (R / ϖ) (PrimePowerApproximation.lowDigitSum sc 6) := by
    intro v X hX
    obtain ⟨u, hu, hd⟩ := BoundedHeightApprox.exists_bounded_approx_filterFamily (w := w) hinj hThetaEstimate hBound35 hΘ hm1 hMLeTheta hKappaMulMSuccLe hNLogEstimate
      (δ := PrimePowerApproximation.lowDigitSum sc 6 / 4) (by positivity) (by linarith)
      (BoundedHeightApprox.log_inv_div_le_sq hLowDigitSixPos (by norm_num) hlo (by linarith) hΘ) v X hX
    refine ⟨nodeWeight v • u, (hu.smul (nodeWeight v)).mono ?_, ?_⟩
    · calc ((nodeWeight v : ℝ≥0) : ℝ) * Θ ^ 10 ≤ 4 * Θ ^ 10 := mul_le_mul_of_nonneg_right (hWeightLeFour v) (by positivity)
        _ ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := hThetaElevenLe
        _ ≤ R / ϖ := hThetaPowLeDiv
    · change dist (nodeWeight v • u) (nodeWeight v • (filterFamily (w := w) m v (gridLiftInt 𝓔 N)).Y X) ≤ PrimePowerApproximation.lowDigitSum sc 6
      rw [MetricCone.dist_smul_smul]
      calc ((nodeWeight v : ℝ≥0) : ℝ) * dist u ((filterFamily (w := w) m v (gridLiftInt 𝓔 N)).Y X) ≤ 4 * (PrimePowerApproximation.lowDigitSum sc 6 / 4) :=
            mul_le_mul (hWeightLeFour v) hd dist_nonneg (by norm_num)
        _ = PrimePowerApproximation.lowDigitSum sc 6 := by ring
  have hTargetLocalBound : ∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (filterFamily (w := w) k v (gridLiftInt targetEquations modulus_eq_step_mul_succ2))) (R / ϖ) (PrimePowerApproximation.lowDigitSum sc 6) := by
    intro v X hX
    obtain ⟨u, hu, hd⟩ := BoundedHeightApprox.exists_bounded_approx_filterFamily (w := w) hTargetDist hNPrimeEstimate hPartitionAux3 hΘ hOneLe29 hKLeTheta hKappaMulKSuccLe hNPrimeLogEstimate
      (δ := PrimePowerApproximation.lowDigitSum sc 6 / 4) (by positivity) (by linarith)
      (BoundedHeightApprox.log_inv_div_le_sq hLowDigitSixPos (by norm_num) hlo (by linarith) hΘ) v X hX
    refine ⟨nodeWeight v • u, (hu.smul (nodeWeight v)).mono ?_, ?_⟩
    · calc ((nodeWeight v : ℝ≥0) : ℝ) * Θ ^ 10 ≤ 4 * Θ ^ 10 := mul_le_mul_of_nonneg_right (hWeightLeFour v) (by positivity)
        _ ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := hThetaElevenLe
        _ ≤ R / ϖ := hThetaPowLeDiv
    · change dist (nodeWeight v • u) (nodeWeight v • (filterFamily (w := w) k v (gridLiftInt targetEquations modulus_eq_step_mul_succ2)).Y X) ≤ PrimePowerApproximation.lowDigitSum sc 6
      rw [MetricCone.dist_smul_smul]
      calc ((nodeWeight v : ℝ≥0) : ℝ) * dist u ((filterFamily (w := w) k v (gridLiftInt targetEquations modulus_eq_step_mul_succ2)).Y X) ≤ 4 * (PrimePowerApproximation.lowDigitSum sc 6 / 4) :=
            mul_le_mul (hWeightLeFour v) hd dist_nonneg (by norm_num)
        _ = PrimePowerApproximation.lowDigitSum sc 6 := by ring
  have hρ : ∀ v : IntegralProjectivePoint, ((gapWeight m k v : ℝ≥0) : ℝ) ≤ Θ := by
    intro v
    cases v with
    | none => simp only [gapWeight, NNReal.coe_zero]; linarith
    | some a =>
      simp only [gapWeight, NNReal.coe_natCast]
      exact (Nat.cast_le.mpr (Nat.sub_le m k)).trans hMLeTheta
  have hLowDigitRatioPos : 0 < PrimePowerApproximation.lowDigitSum sc 6 / (8 * Θ) := by positivity
  have hDeltaLeOne2 : PrimePowerApproximation.lowDigitSum sc 6 / (8 * Θ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hLogInvDelta : Real.log (PrimePowerApproximation.lowDigitSum sc 6 / (8 * Θ))⁻¹ ≤ Θ ^ 2 :=
    BoundedHeightApprox.log_inv_div_le_sq hLowDigitSixPos (by linarith) hlo (by linarith) hΘ
  have hWittShiftedK : ∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (TransferCertificate.reweight (gapWeight m k v) id (filterFamily (w := w) k v (gridLiftInt targetEquations modulus_eq_step_mul_succ2))))
      (R / ϖ) (PrimePowerApproximation.lowDigitSum sc 6) := by
    intro v X hX
    obtain ⟨u₁, hu₁, hd₁⟩ := BoundedHeightApprox.exists_bounded_approx_filterFamily (w := w) hTargetDist hNPrimeEstimate hPartitionAux3 hΘ hOneLe29 hKLeTheta hKappaMulKSuccLe hNPrimeLogEstimate hLowDigitRatioPos hDeltaLeOne2 hLogInvDelta v X hX
    obtain ⟨secondVolume, hu₂, hd₂⟩ := BoundedHeightApprox.dist_partition_le_of_disagreement (w := w) hTargetDist hNPrimeEstimate hPartitionAux3 hΘ hKappaMulKSuccLe hNPrimeLogEstimate hLowDigitRatioPos hDeltaLeOne2 hLogInvDelta X hX
    refine ⟨nodeWeight v • (u₁ ⊞₂ gapWeight m k v • secondVolume), ((hu₁.box (hu₂.smul (gapWeight m k v))).smul (nodeWeight v)).mono ?_, ?_⟩
    · have hr0 : ((gapWeight m k v : ℝ≥0) : ℝ) * Θ ^ 8 ≤ Θ * Θ ^ 8 :=
        mul_le_mul_of_nonneg_right (hρ v) (by positivity)
      have hThetaMulPowEightLe : Θ * Θ ^ 8 ≤ Θ ^ 10 := by
        have : Θ ^ 10 = Θ ^ 2 * Θ ^ 8 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc ((nodeWeight v : ℝ≥0) : ℝ) * (Θ ^ 10 + ((gapWeight m k v : ℝ≥0) : ℝ) * Θ ^ 8) ≤ 4 * (Θ ^ 10 + Θ ^ 10) :=
            mul_le_mul (hWeightLeFour v) (by linarith) (by positivity) (by norm_num)
        _ ≤ Θ * Θ ^ 10 := by
            have hThetaTenNonneg : (0 : ℝ) ≤ Θ ^ 10 := by positivity
            have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ Θ by linarith) hThetaTenNonneg
            linarith
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := hThetaElevenLe
        _ ≤ R / ϖ := hThetaPowLeDiv
    · have hSecondVolumeDistLe : dist secondVolume (partitionValue w.A.toEquivariantModel fun o => id (X o)) ≤ PrimePowerApproximation.lowDigitSum sc 6 / (8 * Θ) := hd₂
      change dist (nodeWeight v • (u₁ ⊞₂ gapWeight m k v • secondVolume))
        (nodeWeight v • ((filterFamily (w := w) k v (gridLiftInt targetEquations modulus_eq_step_mul_succ2)).Y X ⊞₂ gapWeight m k v • partitionValue w.A.toEquivariantModel fun o => id (X o)))
        ≤ PrimePowerApproximation.lowDigitSum sc 6
      rw [MetricCone.dist_smul_smul]
      have hb := MetricCone.dist_box_eq_of_compatible u₁ (gapWeight m k v • secondVolume) ((filterFamily (w := w) k v (gridLiftInt targetEquations modulus_eq_step_mul_succ2)).Y X)
        (gapWeight m k v • partitionValue w.A.toEquivariantModel fun o => id (X o))
      rw [MetricCone.dist_smul_smul] at hb
      have hScaledDistLe : ((gapWeight m k v : ℝ≥0) : ℝ) * dist secondVolume (partitionValue w.A.toEquivariantModel fun o => id (X o)) ≤
          Θ * (PrimePowerApproximation.lowDigitSum sc 6 / (8 * Θ)) := mul_le_mul (hρ v) hSecondVolumeDistLe dist_nonneg (by linarith)
      have hsum : dist (u₁ ⊞₂ gapWeight m k v • secondVolume)
          ((filterFamily (w := w) k v (gridLiftInt targetEquations modulus_eq_step_mul_succ2)).Y X ⊞₂ gapWeight m k v • partitionValue w.A.toEquivariantModel fun o => id (X o)) ≤
          PrimePowerApproximation.lowDigitSum sc 6 / (8 * Θ) + Θ * (PrimePowerApproximation.lowDigitSum sc 6 / (8 * Θ)) := by linarith
      have e1 : PrimePowerApproximation.lowDigitSum sc 6 / (8 * Θ) + Θ * (PrimePowerApproximation.lowDigitSum sc 6 / (8 * Θ)) = PrimePowerApproximation.lowDigitSum sc 6 * ((1 + Θ) / (8 * Θ)) := by
        field_simp
      have e2 : (1 + Θ) / (8 * Θ) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      calc ((nodeWeight v : ℝ≥0) : ℝ) * dist (u₁ ⊞₂ gapWeight m k v • secondVolume)
            ((filterFamily (w := w) k v (gridLiftInt targetEquations modulus_eq_step_mul_succ2)).Y X ⊞₂ gapWeight m k v • partitionValue w.A.toEquivariantModel fun o => id (X o))
          ≤ 4 * (PrimePowerApproximation.lowDigitSum sc 6 * (1 / 4)) := by
            rw [e1] at hsum
            exact mul_le_mul (hWeightLeFour v) (hsum.trans (mul_le_mul_of_nonneg_left e2 hLowDigitSixPos.le)) dist_nonneg (by norm_num)
        _ = PrimePowerApproximation.lowDigitSum sc 6 := by ring
  have hSimplexBound : TransferCertificate.HasUniformBoundedApproximation (StructuralData.scaledPartitionFamily (w := w) (Γ := weightedSimplex targetEquations modulus_eq_step_mul_succ2) 1) ((⌈(ϖ : ℝ) * Θ ^ 8⌉₊ : ℕ) / ϖ) (PrimePowerApproximation.lowDigitSum sc 6) := by
    intro X hX
    obtain ⟨u, hu, hd⟩ := BoundedHeightApprox.dist_partition_le_of_disagreement (w := w) hTargetDist hNPrimeEstimate hPartitionAux3 hΘ hKappaMulKSuccLe hNPrimeLogEstimate hLowDigitSixPos hLowDigitSixLeOne hLogInvLowDigitLeSq X hX
    refine ⟨(1 : ℝ≥0) • u, (hu.smul 1).mono ?_, ?_⟩
    · rw [NNReal.coe_one, one_mul, le_div_iff₀ hVarpiCastPos, mul_comm]
      exact Nat.le_ceil _
    · change dist ((1 : ℝ≥0) • u) ((1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X) ≤ PrimePowerApproximation.lowDigitSum sc 6
      rw [MetricCone.dist_smul_smul, NNReal.coe_one, one_mul]
      exact hd
  have hLogNLeTPow : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := hLogNLe3.trans hThetaLeTRoot
  have hKappaMulSuccLeTPow : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
      have e : Θ ^ 3 = Θ * Θ ^ 2 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact hKappaMulMSuccLe.trans (this.trans (hThetaCubeLe.trans hThetaPowCLeTRoot))
  have hFamilyLe : ∀ v, Le (addLowerEncoding 𝓔 N targetEquations modulus_eq_step_mul_succ2) (filterFamily (w := w) m v (gridLiftInt 𝓔 N))
      (TransferCertificate.reweight (gapWeight m k v) id (filterFamily (w := w) k v (gridLiftInt targetEquations modulus_eq_step_mul_succ2))) (PrimePowerApproximation.lowDigitSum sc 7) := fun v =>
    BlockIndex3.addLowerEncoding_le_filterFamily (B := (modulus_eq_step_mul_succ2 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) hScaleOk hkm2 hinj hTargetDist hPartitionAux3 hNLeK hLogNLeTPow hKappaMulSuccLeTPow v
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ((κ * (k + 1) * q' : ℕ) : ℝ) / modulus_eq_step_mul_succ2 := ⟨_, rfl⟩
  have hIteratedBoundPos : (0 : ℝ) < modulus_eq_step_mul_succ2 := by linarith
  have hTauNonneg : 0 ≤ τ := by rw [hτ]; positivity
  have hKappaProductLeTauMul : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * modulus_eq_step_mul_succ2 := by rw [hτ, div_mul_cancel₀ _ hIteratedBoundPos.ne']
  have hTauLeInvPow2 : τ ≤ (sc.T ^ 9)⁻¹ := by
    rw [hτ, div_le_iff₀ hIteratedBoundPos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    push_cast
    have hQPrimeNonneg : (0 : ℝ) ≤ q' := by positivity
    have hKappaSuccBound : (κ : ℝ) * (k + 1) ≤ sc.T ^ 2 := by
      have : 2 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hTPos.le
      linarith
    have hTSqMulNineLePow : sc.T ^ 2 * sc.T ^ 9 ≤ sc.T ^ c := by
      rw [← pow_add]; exact pow_le_pow_right₀ hOneLeT (by omega)
    calc (κ : ℝ) * (k + 1) * q' * sc.T ^ 9 = q' * ((κ : ℝ) * (k + 1) * sc.T ^ 9) := by ring
      _ ≤ q' * (sc.T ^ 2 * sc.T ^ 9) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hKappaSuccBound (by positivity)) hQPrimeNonneg
      _ ≤ q' * sc.T ^ c := mul_le_mul_of_nonneg_left hTSqMulNineLePow hQPrimeNonneg
      _ ≤ modulus_eq_step_mul_succ2 := hq'
  have hτ1 : τ ≤ 1 := hTauLeInvPow2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT))
  have hVarpiPos2 : 0 < ϖ := NNReal.coe_pos.mp hVarpiCastPos
  have key := hCoSpec (w := w) (sc := sc) (g := g) (κ := κ) (m := m) (k := k) (N := N) (modulus_eq_step_mul_succ2 := modulus_eq_step_mul_succ2) (N₁ := q')
    (𝓔 := 𝓔) (targetEquations := targetEquations) (ϖ := ϖ) (R := R) (R₀ := ⌈(ϖ : ℝ) * Θ ^ 8⌉₊) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps)
    (δ := δ) (δ' := PrimePowerApproximation.lowDigitSum sc 7) (o := PrimePowerApproximation.lowDigitSum sc 6) (e := PrimePowerApproximation.lowDigitSum sc 7) (S := Θ ^ C) (τ := τ)
    hScaleOk hkm2 hVarpiPos2 hHundredDivVarpiLe hThetaPowCLeTRoot hinj hTargetDist hNonzero hWittShiftedM hWittShiftedK hTargetLocalBound hLowDigitSevenNonneg hδ hLowDigitSevenNonneg hFamilyLe hLiftComparison hTauNonneg hτ1 hKappaProductLeTauMul hSimplexBound hControlledApprox ζ hζ hle
  refine TransferCertificate.le_mono_error2 key ?_
  have hS2 : Θ ^ C ≤ sc.T ^ 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
        _ = sc.T := Real.rpow_one _
    exact hThetaPowCLeTRoot.trans (h1.trans (le_self_pow₀ hOneLeT (by norm_num)))
  have hKBoundLeLowDigitSeven : hKBound6 τ (Θ ^ C) ≤ PrimePowerApproximation.lowDigitSum sc 7 :=
    (ZetaTheory.WeightedStepFiberCompatibility.ShearCarryComparison.aux_error_le_two_inv_sq hHundredLeT hTauNonneg hTauLeInvPow2 (by positivity) hS2).trans
      (BoundedHeightApprox.lowDigitSum_seven_ge_of_large sc hHundredLeT)
  have hKBoundNonneg : 0 ≤ hKBound6 τ (Θ ^ C) := by unfold hKBound6; exact Real.sqrt_nonneg _
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hCoNonneg : (0 : ℝ) ≤ Co := by positivity
  have a1 : ((m : ℝ) + 1) * PrimePowerApproximation.lowDigitSum sc 6 ≤ ((m : ℝ) + 1) * PrimePowerApproximation.lowDigitSum sc 7 :=
    mul_le_mul_of_nonneg_left hDigitSumMono3 (by positivity)
  have a2 : (Co : ℝ) * (((m : ℝ) + 1) * PrimePowerApproximation.lowDigitSum sc 6) ≤ Co * (((m : ℝ) + 1) * PrimePowerApproximation.lowDigitSum sc 7) :=
    mul_le_mul_of_nonneg_left a1 hCoNonneg
  have a3 : 100 * (m : ℝ) * hKBound6 τ (Θ ^ C) ≤ 100 * ((m : ℝ) + 1) * PrimePowerApproximation.lowDigitSum sc 7 := by
    have := mul_le_mul (show 100 * (m : ℝ) ≤ 100 * ((m : ℝ) + 1) by linarith) hKBoundLeLowDigitSeven hKBoundNonneg (by positivity)
    linarith
  push_cast
  linarith [mul_nonneg hCoNonneg hδ, mul_nonneg hCoNonneg hLowDigitSevenNonneg, mul_nonneg hm0 hLowDigitSevenNonneg, mul_nonneg (mul_nonneg hCoNonneg hm0) hLowDigitSevenNonneg]

end ZetaTheory.BlockIndex3.Supply
