/- Reading edition
Under admissible data and comparison with modular approximations, shows the rescaled box
family satisfies the quality predicate with radius 5R' + Θ^C, degree 5D + T^c and error 5o
+ T^{-49/50}.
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

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.RescaledBox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter ZetaTheory.Base

theorem rescaled_quality_bounds (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      HasUniformPathApproximation (StructuralData.smul 5 (changeModulus (1 / 5) (fun _ : CoordIndex2 κ m => W) y)) (5 * R' + Θ ^ C) (5 * D + sc.T ^ c) (5 * o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ => ⟨5, 300, fun C c hC hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hSt W _ hWBound hValid y R' D o U δ e₁ S Λ e hOneLeScale hScaleUpper5 hD0 hDT hONonneg hDeltaNonneg he₁ he0
    hLambdaLower3 hScaleLe6 hST hUnitNondegenerate hScaledSum4 hy hMod hApproximation2 hBoxDistLeDelta
  have hs := hSt.scale9
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hSt.theta_ge_hundred
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hThetaPowLeT : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ hOneLeTheta hk).trans hSt.hThetaPowBound
  have hTPowLeH : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ h := fun k hk => (pow_le_pow_right₀ hOneLeT hk).trans hs.hPowLeH
  have hThetaPowTenLeT : Θ ^ 10 ≤ sc.T := hThetaPowLeT 10 (by omega)
  have hTPowSevenLeH : sc.T ^ 7 ≤ h := hTPowLeH 7 (by omega)
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT) hTPowSevenLeH
  have hHPos : 0 < h := by linarith
  have hTenThousandLeThetaSq : (10000 : ℝ) ≤ Θ ^ 2 := by
    have := mul_le_mul hΘ hΘ (by norm_num) hThetaNonneg; linarith
  have hHundredThetaLeThetaSq : 100 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hΘ hThetaNonneg; linarith
  have hTenBillionLeT : (10000000000 : ℝ) ≤ sc.T := by
    have a : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    have b := hThetaPowLeT 5 (by omega)
    norm_num at a
    linarith
  have hLogTLeTheta : Real.log sc.T ≤ Θ := by
    have : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hTPos (le_mul_of_one_le_left hTPos.le hOneLeH)
    linarith [hSt.hLogHTLeTheta]
  have hLogHTSqLe2 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    have : h * sc.T ^ 2 = (h * sc.T) * sc.T := by ring
    rw [this, Real.log_mul (by positivity) (by positivity)]
    linarith [hSt.hLogHTLeTheta]
  have hTwoThetaLeT : 2 * Θ ≤ sc.T := by
    have := hThetaPowLeT 2 (by omega)
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hOneLeW : (1 : ℝ) ≤ W := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne W)
  have hLogNNonneg : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hLogWNonneg : 0 ≤ Real.log W := Real.log_nonneg hOneLeW
  have hWLeN : (W : ℝ) ≤ N := by
    have a : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
    have b := mul_le_mul_of_nonneg_left a (by linarith : (0 : ℝ) ≤ W)
    linarith
  have hLogWLeTheta : Real.log W ≤ Θ := (Real.log_le_log (by linarith) hWLeN).trans hSt.hNLeTwoTheta
  have hTLeW : sc.T ≤ W := by
    have hOneLeSixteenDivEpsPow : (1 : ℝ) ≤ (16 / ε) ^ m :=
      one_le_pow₀ (by rw [le_div_iff₀ hSt.ε_pos]; linarith [hSt.epsBound])
    have a : sc.T ≤ sc.T ^ c := le_self_pow₀ hOneLeT (by omega)
    have b := mul_le_mul_of_nonneg_right hOneLeSixteenDivEpsPow (pow_nonneg hTPos.le c)
    linarith
  have hOneLeLogW : 1 ≤ Real.log W := by
    have he : Real.exp 1 ≤ W := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hM : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by simp [CoordIndex2]
  have hOneLeKappa : (1 : ℝ) ≤ κ := by
    have : 0 < κ := by
      rw [hSt.hKeyEq]
      exact Nat.ceil_pos.mpr (by have := hSt.ε_pos; positivity)
    exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ m := by positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.sqrt ((Fintype.card (CoordIndex2 κ m) : ℝ) * (Real.log N + Real.log W)) :=
    ⟨_, rfl⟩
  have hSigmaSqEq : σ ^ 2 = (Fintype.card (CoordIndex2 κ m) : ℝ) * (Real.log N + Real.log W) := by
    rw [hσ, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]
  have hSigmaNonneg : 0 ≤ σ := by rw [hσ]; exact Real.sqrt_nonneg _
  have hσ1 : 1 ≤ σ := by
    have hk : (1 : ℝ) ≤ κ * (m + 1) := by
      have := mul_le_mul hOneLeKappa (by linarith : (1 : ℝ) ≤ m + 1) zero_le_one (by linarith); linarith
    have hsum : (1 : ℝ) ≤ Real.log N + Real.log W := by linarith
    have : 1 ≤ σ ^ 2 := by
      rw [hSigmaSqEq, hM]
      have := mul_le_mul hk hsum zero_le_one (by linarith)
      linarith
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self hSigmaNonneg hlt
    linarith
  have hSigmaLeThetaSq : σ ≤ Θ ^ 2 := by
    have a1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hSt.hKappaLeTheta (by linarith [hSt.hmLeTheta2]) (by positivity) hThetaNonneg
    have a2 : Real.log N + Real.log W ≤ 2 * Θ := by linarith [hSt.hNLeTwoTheta]
    have a3 : (κ : ℝ) * (m + 1) * (Real.log N + Real.log W) ≤ Θ * (Θ + 1) * (2 * Θ) :=
      mul_le_mul a1 a2 (by linarith) (by positivity)
    have hThetaSqMulGapNonneg : 0 ≤ Θ ^ 2 * (Θ ^ 2 - 2 * Θ - 2) := mul_nonneg (by positivity) (by linarith)
    have : σ ^ 2 ≤ (Θ ^ 2) ^ 2 := by rw [hSigmaSqEq, hM]; linarith
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self (by positivity) hlt
    linarith
  have hSigmaLeT : σ ≤ sc.T := hSigmaLeThetaSq.trans (hThetaPowLeT 2 (by omega))
  have hLogProdLeSigmaSq : Real.log ((∏ _α : CoordIndex2 κ m, (N : ℝ)) * ∏ _α : CoordIndex2 κ m, (W : ℝ)) ≤ σ ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (pow_ne_zero _ (ne_of_gt (by linarith))) (pow_ne_zero _ (ne_of_gt (by linarith))),
      Real.log_pow, Real.log_pow, hSigmaSqEq]
    exact le_of_eq (by ring)
  have hLogSigmaDivInvTNonneg : 0 ≤ Real.log (σ / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 hOneLeT)
  have hL : Real.log (σ / sc.T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have : Real.log (σ * sc.T) ≤ Real.log (sc.T ^ 2) :=
      Real.log_le_log (mul_pos (by linarith) hTPos) (by rw [sq]; exact mul_le_mul_of_nonneg_right hSigmaLeT hTPos.le)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hA : 220 * σ * (1 + Real.log (σ / sc.T⁻¹)) + 10 ≤ 661 * Θ ^ 3 := by
    have h1 : σ * (1 + Real.log (σ / sc.T⁻¹)) ≤ Θ ^ 2 * (1 + 2 * Θ) :=
      mul_le_mul hSigmaLeThetaSq (by linarith) (by linarith) (by positivity)
    have t2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_right hΘ (sq_nonneg Θ); linarith
    linarith
  have hScaledThetaCubeLeFifth : 3306 * Θ ^ 3 ≤ Θ ^ 5 := by
    have := mul_le_mul_of_nonneg_right hTenThousandLeThetaSq (pow_nonneg hThetaNonneg 3)
    have := pow_nonneg hThetaNonneg 3
    linarith
  have hOneLeThetaCube : 1 ≤ Θ ^ 3 := one_le_pow₀ hOneLeTheta
  have hsq : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
    rw [← Real.rpow_add hTPos]; norm_num
  have hs0 : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hTPos.le _
  have hTenLeSqrtT : 10 ≤ sc.T ^ (1 / 2 : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self hs0 hlt
    linarith
  have hss : 10 * sc.T ^ (1 / 2 : ℝ) ≤ sc.T := by
    have := mul_le_mul_of_nonneg_right hTenLeSqrtT hs0; linarith
  have hThetaFifthLeSqrtT : Θ ^ 5 ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : Θ ^ 5 * Θ ^ 5 ≤ sc.T := by linarith [hThetaPowTenLeT]
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self hs0 hlt
    linarith
  have hHundredLeTSq : (100 : ℝ) ≤ sc.T ^ 2 := by
    have := mul_le_mul hOneLeT hHundredLeT (by norm_num) hTPos.le; linarith
  have hTLeTSq : sc.T ≤ sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_right hOneLeT hTPos.le; linarith
  have hTSqLeHTSq : sc.T ^ 2 ≤ h * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_right hOneLeH (sq_nonneg sc.T); linarith
  have hr : ApproxRegime (h * sc.T ^ 2) sc.T sc.T⁻¹ := by
    refine ⟨?_, by linarith, ?_, ?_, le_of_eq (one_div _), inv_le_one_of_one_le₀ hOneLeT, ⟨sc.ω, ?_⟩⟩
    · linarith
    · linarith
    · have hTPowSixLeH : sc.T ^ 6 ≤ h := hTPowLeH 6 (by omega)
      have : sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hTPowSixLeH (by positivity)
    · have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
      have hHMulTSqLeHTSq : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hHPos.le hOneLeH) (sq_nonneg sc.T); linarith
      calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 :=
            pow_le_pow_left₀ (by positivity) hHMulTSqLeHTSq 140
        _ = (h * sc.T) ^ 280 := by ring
        _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hOneLeHT (by omega)
        _ ≤ sc.ω.Λ := hs.lambdaLe
  have hHTNonneg : 0 ≤ h * sc.T := by positivity
  have a1 : h * sc.T * 10000000000 ≤ h * sc.T * sc.T := mul_le_mul_of_nonneg_left hTenBillionLeT hHTNonneg
  have a2 : sc.T ^ 8 ≤ h * sc.T := by
    have := mul_le_mul_of_nonneg_right hTPowSevenLeH hTPos.le; linarith
  have a3 : 100 * sc.T ^ 7 ≤ sc.T ^ 8 := by
    have := mul_le_mul_of_nonneg_right hHundredLeT (pow_nonneg hTPos.le 7); linarith
  have hP : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 7 := by
    have := mul_le_mul_of_nonneg_left (hLogHTSqLe2.trans hTwoThetaLeT) (pow_nonneg hTPos.le 6); linarith
  have hTEightLeTPow : sc.T ^ 8 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
  have hDLeHTSq : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hD1 : D + 10 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hTSevenNonneg2 : 0 ≤ sc.T ^ 7 := pow_nonneg hTPos.le 7
  have hRootTLower : (53 : ℝ) ≤ sc.T ^ (1 / 50 : ℝ) := by
    have b : (53 : ℝ) ^ 50 ≤ sc.T := by
      have a : (53 : ℝ) ^ 50 ≤ Θ ^ 50 := pow_le_pow_left₀ (by norm_num) (by linarith) 50
      linarith [hThetaPowLeT 50 (by omega)]
    calc (53 : ℝ) = ((53 : ℝ) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) b (by norm_num)
  have hInvTBound : 53 * sc.T⁻¹ ≤ sc.T ^ (-(49 / 50 : ℝ)) := by
    have hsplit : sc.T ^ (-(49 / 50 : ℝ)) = sc.T⁻¹ * sc.T ^ (1 / 50 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hTPos]; norm_num
    rw [hsplit]
    have : 0 < sc.T⁻¹ := inv_pos.mpr hTPos
    have := mul_le_mul_of_nonneg_left hRootTLower this.le
    linarith
  have hTInvLeOne : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeT
  have hThetaPowLe : Θ ^ 5 ≤ Θ ^ C := pow_le_pow_right₀ hOneLeTheta hC
  have hRLeT : R' ≤ sc.T := by linarith
  have hR1 : R' + 100 * (((1 / 5 : ℝ≥0) : ℝ) + 2) * σ * (1 + Real.log (σ / sc.T⁻¹)) + 10 ≤ sc.T := by
    push_cast; linarith
  have hMainBound := pathApprox_changeModulus (q := fun _ : CoordIndex2 κ m => N) (y := y) hr (1 / 5)
    (by exact_mod_cast (by linarith : (1 / 5 : ℝ) ≤ sc.T)) (fun _ : CoordIndex2 κ m => W) hσ1 hSigmaLeT hLogProdLeSigmaSq hRLeT hR1 hDLeHTSq hy
  have hKeyEstimate := smul_compatibility hr 5 (by exact_mod_cast (by linarith : (5 : ℝ) ≤ sc.T)) hR1 hD1 hMainBound
  refine pathApprox_mono hKeyEstimate ?_ ?_ ?_
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith

end ZetaTheory.Base.RescaledBox
