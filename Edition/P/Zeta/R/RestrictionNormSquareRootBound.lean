/- Reading edition
Proves the elementary inequality Θ(Θ + 2) ≤ Θ³ for Θ ≥ 100 and bounds a real-valued norm
of the restricted graded family by a square-root logarithmic term plus error terms.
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
public import P.Zeta.E.ExtendedWeightProfileAndSpanBounds
public import P.Zeta.E.ExistenceOfGoodLocalApproximants
public import P.Zeta.Q.QuarticTailErrorAbsorption

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.AuxiliaryWitnesses

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter

theorem mul_add_two_le_cube {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 2) ≤ Θ ^ 3 := by
  have h1 : Θ + 2 ≤ Θ ^ 2 := by nlinarith
  calc Θ * (Θ + 2) ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = Θ ^ 3 := by ring

theorem restrict_norm_le_sqrt_log (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      familyNorm (restrict2 1 (fun _ : CoordIndex2 κ m => q) y) ≤
        Real.sqrt (Fintype.card (CoordIndex2 κ m) * (m * (Real.log ε⁻¹ + 2))) + e₁ + e + lowDigitSum sc 9 := by
  obtain ⟨ceThreshold, hC⟩ := LocalApproximantExistence.exists_good_local_approximants hH
  refine ⟨ceThreshold, fun ce hce => ?_⟩
  obtain ⟨c₀, hC⟩ := hC ce hce
  refine ⟨0, max c₀ 3000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hS W q q₁ _ _ _ hWBound hqW hQOneLeQ hq₁ y R' D o U δ e₁ Λ e hRNonneg hD0 hD1 hONonneg
    hRadiusPrime hδ he₁ he hLambdaLower3 hGDivEPowLeLambda hUnitNondegenerate hScaledSum4 hwAux7 hLiftComparison hValSub4 hcell
  have hc0 : c₀ ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
  have hPowFourLeTen : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hQLeW : (q : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen) hqW
  have hCastWLeN : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen) hWBound
  have hCastQOneLeQ : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen) hQOneLeQ
  have hScaleLeW : (16 / ε) ^ m * sc.T ^ c ≤ W := hq₁.trans (hCastQOneLeQ.trans hQLeW)
  have hWLeN : W ≤ N := by exact_mod_cast hCastWLeN
  obtain ⟨ζ, hζ⟩ := hC C c hc0 B x w sc h η ε Θ m κ kl logTwoSteps N R hS W hScaleLeW hWLeN
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hHundredLeTheta
  have hThetaPowLeT : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta hc3) hS.hThetaPowBound
  have hThetaCubeLeTRpow : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hTPos.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact hThetaPowLeT
  have hε0 : 0 < ε := hS.ε_pos
  have hLogInvEpsNonneg : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by
    rw [one_le_inv₀ hε0]; exact le_trans hS.epsBound (by norm_num))
  have hLogInvEpsLeTheta : Real.log ε⁻¹ ≤ Θ :=
    le_trans (le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hε0)) (by linarith)) hS.hInvEpsLeTheta
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have hMLeTheta : (m : ℝ) ≤ Θ := hS.hmLeTheta2
  have hKappaLeTheta2 : (κ : ℝ) ≤ Θ := hS.hKappaLeTheta
  have hKappaPos : 0 < κ := by
    rw [hS.hKeyEq]; exact Nat.ceil_pos.mpr (by positivity)
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by
    simp only [CoordIndex2, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hIndexCardPos : (0 : ℝ) < Fintype.card (CoordIndex2 κ m) := by
    rw [hcard]; have : (0 : ℝ) < κ := by exact_mod_cast hKappaPos
    positivity
  have hσ : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hcard]
    refine le_trans ?_ hThetaCubeLeTRpow
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 2) :=
      mul_le_mul hKappaLeTheta2 (by linarith) (by positivity) (by linarith)
    exact h1.trans (mul_add_two_le_cube hHundredLeTheta)
  set logScale : ℝ := Real.sqrt (m * (Real.log ε⁻¹ + 2)) with hSqrtDef2
  have hRadicandNonneg : 0 ≤ (m : ℝ) * (Real.log ε⁻¹ + 2) := by positivity
  have hLogScaleSq : logScale ^ 2 = m * (Real.log ε⁻¹ + 2) := Real.sq_sqrt hRadicandNonneg
  have hOneLeLogScale : 1 ≤ logScale := by
    rw [hSqrtDef2, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num : (1 : ℝ) ≤ 1 * 2)
      (mul_le_mul hm1 (by linarith) (by norm_num) (by linarith)))
  have hLogScaleLeTRpow : logScale ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hThetaCubeLeTRpow
    have h1 : logScale ≤ logScale ^ 2 := le_self_pow₀ hOneLeLogScale (by norm_num)
    have h2 : (m : ℝ) * (Real.log ε⁻¹ + 2) ≤ Θ * (Θ + 2) :=
      mul_le_mul hMLeTheta (by linarith) (by positivity) (by linarith)
    rw [hLogScaleSq] at h1
    exact h1.trans (h2.trans (mul_add_two_le_cube hHundredLeTheta))
  have hIndexEstimate := fun α : CoordIndex2 κ m => (ExtendedStepProfile.extended_step_profile_properties hS.hh hS.hη hS.eta_le_one_div_fifty hε0 hS.epsBound hS.m_pos hS.hKTwoEq hS.kl_eq
    α.2).2.2.2 sc.n hS.mLeN
  have hFamilyBound3 : ∀ α : CoordIndex2 κ m, crossEnergy sc.n ((extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η)
      ((extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η) ≤ logScale ^ 2 := fun α => hLogScaleSq ▸ hIndexEstimate α
  have hsq : Real.sqrt (Fintype.card (CoordIndex2 κ m)) ≠ 0 := (Real.sqrt_pos.mpr hIndexCardPos).ne'
  have hle : Le liftAdd y (StructuralData.stack fun α => (ζ α).toStructuralData)
      (e₁ / Real.sqrt (Fintype.card (CoordIndex2 κ m)) * Real.sqrt (Fintype.card (CoordIndex2 κ m))) := by
    rw [div_mul_cancel₀ _ hsq]
    exact hcell ζ hζ
  have hFamilyEstimate : ∀ X : SampleDomain → ∀ α : CoordIndex2 κ m, ZMod ((fun _ : CoordIndex2 κ m => N) α), Uniform2 X →
      norm2 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    rw [← unselectedFactor_eq_normFromZero y X hX]
    exact (UnselectedFactorBounds.unselectedFactor_le_of_wittInputs hRNonneg hONonneg hwAux7).trans hRadiusPrime
  have hCombinedEstimate := QuarticTailAbsorption.sqrt_error_add_remainder_le_low_digit_sum hS.prime_power_scale_of_bounds hIndexCardPos.le hσ hLambdaLower3 hGDivEPowLeLambda
  have hsum : ∑ α : CoordIndex2 κ m, crossEnergy sc.n ((extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η)
      ((extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η) ≤ Fintype.card (CoordIndex2 κ m) * (m * (Real.log ε⁻¹ + 2)) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun α : CoordIndex2 κ m => crossEnergy sc.n
      ((extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η) ((extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η)) (m * (Real.log ε⁻¹ + 2))
      (fun α _ => hIndexEstimate α)
    simpa [Finset.card_univ, nsmul_eq_mul] using this
  have hSqrtSumLe := Real.sqrt_le_sqrt hsum
  have hScalePowerNonneg : 0 ≤ lowDigitSum sc 9 := Real.rpow_nonneg hTPos.le _
  unfold familyNorm
  split_ifs with hX
  · have hb := WideExpansionSupport.norm_restrict_le_sqrt_energy (w := w) (sc := sc) hS.prime_power_scale_of_bounds hσ hOneLeLogScale hLogScaleLeTRpow (q := fun _ : CoordIndex2 κ m => N)
      (D := fun _ : CoordIndex2 κ m => W) (q' := fun _ : CoordIndex2 κ m => q)
      (p' := fun α : CoordIndex2 κ m => (extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η) hFamilyBound3
      (fun _ => le_trans (mul_le_mul_of_nonneg_left hPowFourLeTen (Nat.cast_nonneg _)) hqW)
      (fun _ => le_trans (mul_le_mul_of_nonneg_left hPowFourLeTen (Nat.cast_nonneg _)) hWBound) y hFamilyEstimate hζ hle hLiftComparison
      hX.choose_spec
    refine hb.trans ?_
    have hSqrtCardProductEq : (e₁ / Real.sqrt (Fintype.card (CoordIndex2 κ m)) + thirdOrderTolerance sc / 2) * Real.sqrt (Fintype.card (CoordIndex2 κ m)) =
        e₁ + thirdOrderTolerance sc / 2 * Real.sqrt (Fintype.card (CoordIndex2 κ m)) := by
      rw [add_mul, div_mul_cancel₀ _ hsq]
    rw [hSqrtCardProductEq]
    linarith
  · have := Real.sqrt_nonneg (Fintype.card (CoordIndex2 κ m) * (m * (Real.log ε⁻¹ + 2)))
    linarith

end ZetaTheory.Base.AuxiliaryWitnesses
