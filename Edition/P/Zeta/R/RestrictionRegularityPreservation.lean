/- Reading edition
Shows that modulus restriction preserves the three-parameter regularity predicate on
graded families, shifting the three parameters by Θ^C, T^c, and T^(-49/50) along the
modulus tower.
-/

module

public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.B.BandBlockWeightBasicProperties
public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.U.UnselectedFactorWittBound
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.R.RestrictionDomination
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.S.StackedModulusChange
public import P.Zeta.N.NormBoundsForRestrictedFamilies

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.AuxiliaryWitnesses

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter

theorem restrict_regularity_bounds (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N],
    WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : CoordIndex2 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      HasUniformPathApproximation y R' D o → AsympMonotone y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      UniformStackApproximation sc (fun α : CoordIndex2 κ m => (bandBlockWeight η m α.2).toBoundedStep h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc W ((extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η), (∀ α, CellApproximationBounds (ζ α)) →
        Le liftAdd y (StructuralData.stack fun α => (ζ α).toStructuralData) e₁) →
      HasUniformPathApproximation (restrict2 1 (fun _ : CoordIndex2 κ m => q) y) (R' + Θ ^ C) (D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ => ⟨4, 280, ?_⟩⟩
  intro C c hC hc B x w sc h η ε Θ m κ kl logTwoSteps N R _ hS W q q₁ _ _ _ hWBound hqW hOneLeQ hq₁ y R' D o U δ e₁ Λ e hRNonneg hD0
    hDEstimate ho hRadiusPrime hδ he₁ he hΛ hScaleLe6 hUnitNondegenerate hScaledSum4 hwAux7 hLiftComparison hValSub4 affine_height_linear_forms_le_add_const
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hS.prime_power_scale_of_bounds.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have hBillionLeT : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have hFourLeT : (4 : ℝ) ≤ sc.T := le_trans (by norm_num) hBillionLeT
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hFourLeT
  have hTenPowFiftyLeT : (10 : ℝ) ^ (50 : ℕ) ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  clear hT
  have hΘ : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaFifthLeT : Θ ^ 5 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta (by omega)) hS.hThetaPowBound
  have hHundredThetaFourthLeT : 100 * Θ ^ 4 ≤ sc.T := by
    have h' : 100 * Θ ^ 4 ≤ Θ ^ 5 := by
      rw [show Θ ^ 5 = Θ * Θ ^ 4 by ring]
      exact mul_le_mul_of_nonneg_right hΘ (pow_nonneg hThetaNonneg 4)
    linarith
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta (by norm_num)) hThetaFifthLeT
  have hσ1 : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ hOneLeTheta
  have hTPowLeTPowC : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ hOneLeT hk
  have hh : sc.T ^ c ≤ h := hS.scale9.hPowLeH
  have hOneLeSmallH : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT) hh
  have hTSixthLeSmallH : sc.T ^ 6 ≤ h := le_trans (hTPowLeTPowC 6 (by omega)) hh
  have hLogHTLeTheta2 : Real.log (h * sc.T) ≤ Θ := hS.hLogHTLeTheta
  have hHTPowLeLambda : (h * sc.T) ^ c ≤ sc.ω.Λ := hS.scale9.lambdaLe
  set H := h * sc.T with hHEq2
  have hTLeH : sc.T ≤ H := by rw [hHEq2]; exact le_mul_of_one_le_left hTPos.le hOneLeSmallH
  have hOneLeH : (1 : ℝ) ≤ H := le_trans hOneLeT hTLeH
  have hHPos : 0 < H := by linarith
  have hBillionLeH : (10 : ℝ) ^ 9 ≤ H := le_trans hBillionLeT hTLeH
  have hTenLeH : (10 : ℝ) ≤ H := le_trans (by norm_num) hBillionLeH
  have hr : ApproxRegime (H ^ 2) sc.T (1 / sc.T) :=
    { hHundredLe7 := le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_left₀ (by norm_num) hTenLeH 2)
      hBase3 := hBillionLeT
      hScaleLe10 := le_trans hTLeH (le_self_pow₀ hOneLeH (by norm_num))
      hPowMulLe2 := by
        calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
          _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right hTSixthLeSmallH (by positivity)
          _ ≤ h ^ 2 * sc.T ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeSmallH (by norm_num)) (by positivity)
          _ = H ^ 2 := by rw [hHEq2]; ring
      lo_le2 := le_rfl
      hInvLeOne := by rw [div_le_one hTPos]; exact hOneLeT
      output := ⟨sc.ω, by
        calc (H ^ 2) ^ 140 = H ^ 280 := by ring
          _ ≤ H ^ c := pow_le_pow_right₀ hOneLeH (by omega)
          _ ≤ sc.ω.Λ := hHTPowLeLambda⟩ }
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by
    simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
  have hLogNNonneg : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hLogProdNBound : Real.log (∏ _α : CoordIndex2 κ m, (N : ℝ)) ≤ (Θ ^ 2) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
    have hKappaLeTheta2 : (κ : ℝ) ≤ Θ := hS.hKappaLeTheta
    have hMSuccLeTwoTheta : (m : ℝ) + 1 ≤ 2 * Θ := by linarith [hS.hmLeTheta2]
    calc (κ : ℝ) * (m + 1) * Real.log N ≤ Θ * (2 * Θ) * Θ := by
          apply mul_le_mul _ hS.hNLeTwoTheta hLogNNonneg (mul_nonneg hThetaNonneg (by linarith))
          exact mul_le_mul hKappaLeTheta2 hMSuccLeTwoTheta (by positivity) hThetaNonneg
      _ ≤ (Θ ^ 2) ^ 2 := by
          rw [show Θ * (2 * Θ) * Θ = 2 * Θ ^ 3 by ring, show (Θ ^ 2) ^ 2 = Θ * Θ ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hThetaNonneg 3)
  set s := sc.T ^ (1 / 2 : ℝ) with hsDef
  have hs0 : 0 ≤ s := Real.rpow_nonneg hTPos.le _
  have hss : s * s = sc.T := by rw [hsDef, ← Real.rpow_add hTPos]; norm_num
  have hTwoLeS : 2 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have : s * s < 2 * 2 := mul_self_lt_mul_self hs0 hlt
    linarith
  have hSLeHalfT : s ≤ sc.T / 2 := by
    have : 2 * s ≤ s * s := mul_le_mul_of_nonneg_right hTwoLeS hs0
    linarith
  have hRPrimeLeS : R' ≤ s := by linarith
  have hLogTLeTheta : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log hTPos hTLeH) hLogHTLeTheta2
  have hLogThetaLeTheta : Real.log Θ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Θ)
    linarith
  have hK : 20 * ((1 : ℝ≥0) : ℝ) * Θ ^ 2 * (1 + Real.log (Θ ^ 2 / (1 / sc.T))) + 2 ≤ Θ ^ 4 := by
    rw [NNReal.coe_one, one_div, div_inv_eq_mul, Real.log_mul (pow_pos (by linarith) 2).ne' hTPos.ne',
      Real.log_pow]
    have hA : 1 + (((2 : ℕ) : ℝ) * Real.log Θ + Real.log sc.T) ≤ 4 * Θ := by push_cast; linarith
    have hQ : 100 * Θ ^ 3 ≤ Θ ^ 4 := by
      calc 100 * Θ ^ 3 = Θ ^ 3 * 100 := by ring
        _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left hΘ (pow_nonneg hThetaNonneg 3)
        _ = Θ ^ 4 := by ring
    have hOneLeThetaCube : (1 : ℝ) ≤ Θ ^ 3 := one_le_pow₀ hOneLeTheta
    calc 20 * 1 * Θ ^ 2 * (1 + (((2 : ℕ) : ℝ) * Real.log Θ + Real.log sc.T)) + 2
        ≤ 20 * 1 * Θ ^ 2 * (4 * Θ) + 2 := by gcongr
      _ = 80 * Θ ^ 3 + 2 := by ring
      _ ≤ Θ ^ 4 := by linarith
  have hρ : ((1 : ℝ≥0) : ℝ) ≤ sc.T := by rw [NNReal.coe_one]; exact hOneLeT
  have hRT : R' ≤ sc.T := by linarith
  have hR'' : R' + 20 * ((1 : ℝ≥0) : ℝ) * Θ ^ 2 * (1 + Real.log (Θ ^ 2 / (1 / sc.T))) + 2 ≤ sc.T := by
    linarith
  have hD' : D ≤ H ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by positivity)]
    calc D * 10 ^ 9 ≤ D * H := mul_le_mul_of_nonneg_left hBillionLeH hD0
      _ ≤ H * H := mul_le_mul_of_nonneg_right hDEstimate hHPos.le
      _ = H ^ 2 := by ring
  have key := pathApprox_restrictModulus hr 1 hρ (fun _ : CoordIndex2 κ m => q) hσ1 hThetaSqLeT hLogProdNBound hRT hR'' hD' hwAux7
  refine pathApprox_mono key ?_ ?_ ?_
  ·
    have : Θ ^ 4 ≤ Θ ^ C := pow_le_pow_right₀ hOneLeTheta (by omega)
    linarith
  ·
    rw [Real.log_pow]
    have hFourThetaLeT : 4 * Θ ≤ sc.T := by
      calc 4 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) hThetaNonneg
        _ = Θ ^ 2 := by ring
        _ ≤ sc.T := hThetaSqLeT
    have hTSeventhLeTPowC : sc.T ^ 7 ≤ sc.T ^ c := hTPowLeTPowC 7 (by omega)
    have hTSixthNonneg : 0 ≤ sc.T ^ 6 := by positivity
    have h' : 2 * sc.T ^ 6 * (((2 : ℕ) : ℝ) * Real.log H) ≤ sc.T ^ 7 := by
      push_cast
      calc 2 * sc.T ^ 6 * (2 * Real.log H) = sc.T ^ 6 * (4 * Real.log H) := by ring
        _ ≤ sc.T ^ 6 * sc.T := mul_le_mul_of_nonneg_left (by linarith) hTSixthNonneg
        _ = sc.T ^ 7 := by ring
    linarith
  ·
    have hTenLeTFiftiethRoot : (10 : ℝ) ≤ sc.T ^ (1 / 50 : ℝ) := by
      calc (10 : ℝ) = ((10 : ℝ) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ sc.T ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) hTenPowFiftyLeT (by norm_num)
    have hFiveDivTBound : (2 * ((1 : ℝ≥0) : ℝ) + 3) * (1 / sc.T) ≤ sc.T ^ (-(49 / 50 : ℝ)) := by
      calc (2 * ((1 : ℝ≥0) : ℝ) + 3) * (1 / sc.T) = 5 * sc.T ^ (-1 : ℝ) := by
            rw [NNReal.coe_one, Real.rpow_neg_one]
            ring
        _ ≤ sc.T ^ (1 / 50 : ℝ) * sc.T ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hTPos.le _)
        _ = sc.T ^ (-(49 / 50 : ℝ)) := by
            rw [← Real.rpow_add hTPos]
            norm_num
    linarith

end ZetaTheory.Base.AuxiliaryWitnesses
