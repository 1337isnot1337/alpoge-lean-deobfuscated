/- Reading edition
Transfers the local-approximant comparison inequality under modulus restriction from scale
W down to scale q1, increasing the error bound by e plus a scaling tail.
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
public import P.Zeta.E.ExistenceOfGoodLocalApproximants
public import P.Zeta.E.ExistenceOfLargeModulusApproximants
public import P.Zeta.R.RestrictionTailErrorAbsorption
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.AuxiliaryWitnesses

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter

theorem restrict_le_lower_modulus_stack (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      ∀ ζ₁ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc q₁ ((extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η), (∀ α, CellApproximationBounds (ζ₁ α)) →
        Le liftAdd (restrict2 1 (fun _ : CoordIndex2 κ m => q) y) (StructuralData.stack fun α => (ζ₁ α).toStructuralData) (e₁ + e + lowDigitSum sc 9) := by
  obtain ⟨cThreshold, hC⟩ := LocalApproximantExistence.exists_good_local_approximants hH
  obtain ⟨fThreshold, hF⟩ := LargeModulusApproximants.exists_large_modulus_approximants hH
  refine ⟨max cThreshold fThreshold, fun ce hce => ?_⟩
  obtain ⟨cLowerBound, hC⟩ := hC ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cF, hF⟩ := hF ce (le_trans (le_max_right _ _) hce)
  refine ⟨0, max (max cLowerBound cF) 3000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hS W q q₁ _ _ _ hWBound hqW hQOneLeQ hq₁ y R' D o U δ e₁ Λ e hRNonneg hD0 hD1 hONonneg
    hRadiusPrime hδ he₁ he hLambdaLower3 hGDivEPowLeLambda hUnitNondegenerate hScaledSum4 hwAux7 hLiftComparison hValSub4 hcell ζ₁ hζ₁
  have hAuxLeC : cLowerBound ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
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
  obtain ⟨ζ, hζ⟩ := hC C c hAuxLeC B x w sc h η ε Θ m κ kl logTwoSteps N R hS W hScaleLeW hWLeN
  obtain ⟨Q, hQNeZero, hW, hLogQ, hBound⟩ := hF C c hcF B x w sc h η ε Θ m κ kl logTwoSteps N R hS W hCastWLeN
  haveI : NeZero Q := hQNeZero
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hHundredLeTheta
  have hThetaPowLeT : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta hc3) hS.hThetaPowBound
  have hThetaCubeLeTRpow : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hTPos.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact hThetaPowLeT
  have hMLeTheta : (m : ℝ) ≤ Θ := hS.hmLeTheta2
  have hKappaLeTheta2 : (κ : ℝ) ≤ Θ := hS.hKappaLeTheta
  have hKappaPos : 0 < κ := by
    rw [hS.hKeyEq]; exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by
    simp only [CoordIndex2, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hIndexCardPos : (0 : ℝ) < Fintype.card (CoordIndex2 κ m) := by
    rw [hcard]; have : (0 : ℝ) < κ := by exact_mod_cast hKappaPos
    positivity
  have hσ : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hcard]
    refine le_trans ?_ hThetaCubeLeTRpow
    have : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hKappaLeTheta2 (by linarith) (by linarith) (by linarith)
    nlinarith
  have hConstQPair := le_restrict_restrict (q' := fun _ : CoordIndex2 κ m => q) (q₁' := fun _ : CoordIndex2 κ m => q₁) y
    (StructuralData.stack fun α => (ζ α).toStructuralData) (hcell ζ hζ) hLiftComparison hS.prime_power_scale_of_bounds hσ (fun _ => hWBound) (fun _ => hQOneLeQ)
    (fun _ => le_trans hQOneLeQ hQLeW)
  have hQOneMulTFourthLeW : (q₁ : ℝ) * sc.T ^ 4 ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left hPowFourLeTen (Nat.cast_nonneg _)) (le_trans hQOneLeQ hQLeW)
  have hConstWQOne := restrict_stack_change_modulus (q := fun _ : CoordIndex2 κ m => W) (q' := fun _ : CoordIndex2 κ m => q₁)
    (Q := fun _ : CoordIndex2 κ m => Q) (a := fun α : CoordIndex2 κ m => (extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η)
    (fun _ => hQOneMulTFourthLeW) (fun _ => hW) (fun _ => hLogQ) hS.prime_power_scale_of_bounds hσ (fun α => (hBound α).some) hζ hζ₁
  have h3 := le_of_close_right hConstQPair hConstWQOne
  have hScaleEstimate := RestrictionTailBound.combined_err_le_tail_nine hS.prime_power_scale_of_bounds hIndexCardPos.le hσ hLambdaLower3 hGDivEPowLeLambda
  exact le_mono_error2 h3 (by linarith)

end ZetaTheory.Base.AuxiliaryWitnesses
