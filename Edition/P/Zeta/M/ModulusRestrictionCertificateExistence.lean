/- Reading edition
Combines restriction estimates along a three-step modulus tower q1, q, W below N to
construct an output package from a graded family bounded by stacked local approximants.
-/

module

public import P.Zeta.R.RestrictionRegularityPreservation
public import P.Zeta.R.RestrictionNormSquareRootBound
public import P.Zeta.R.RestrictionValuationDomination
public import P.Zeta.R.RestrictionLowerModulusComparison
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

namespace ZetaTheory.Base

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter

theorem exists_restricted_package (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∃ C c : ℕ,
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N],
    WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R → ∀ β : ℝ, β ≤ 1 / 20 →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : CoordIndex2 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      HasUniformPathApproximation y R' D o → AsympMonotone y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      UniformStackApproximation sc (fun α : CoordIndex2 κ m => (bandBlockWeight η m α.2).toBoundedStep h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc W ((extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η), (∀ α, CellApproximationBounds (ζ α)) →
        Le liftAdd y (StructuralData.stack fun α => (ζ α).toStructuralData) e₁) →
      ∃ I : BlockApproximationData (w := w) sc h η β m (Fin κ) q q₁ (fun α => bandBlockWeight η m α.2) (-(kl : ℤ))
          (D + sc.T ^ c) (R' + Θ ^ C) (o + sc.T ^ (-(49 / 50 : ℝ)))
          (Real.sqrt (Fintype.card (CoordIndex2 κ m) * (m * (Real.log ε⁻¹ + 2))) + e₁ + e + lowDigitSum sc 9)
          (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + lowDigitSum sc 2)
          ((e₁ + e + lowDigitSum sc 9) / Real.sqrt (Fintype.card (CoordIndex2 κ m)))
          (sc.T ^ (1 / 1000 : ℝ)) 2 0,
        I.y = restrict2 1 (fun _ => q) y := by
  obtain ⟨a₁, hA₁⟩ := AuxiliaryWitnesses.restrict_regularity_bounds hH
  obtain ⟨a₂, hA₂⟩ := AuxiliaryWitnesses.restrict_norm_le_sqrt_log hH
  obtain ⟨a₃, hThirdThreshold⟩ := AuxiliaryWitnesses.restrict_dominates_band_weight hH
  obtain ⟨a₄, hFourthThreshold⟩ := AuxiliaryWitnesses.restrict_le_lower_modulus_stack hH
  refine ⟨max (max a₁ a₂) (max a₃ a₄), fun ce hce => ?_⟩
  obtain ⟨C₁, c₁, h₁⟩ := hA₁ ce (by omega)
  obtain ⟨C₂, c₂, h₂⟩ := hA₂ ce (by omega)
  obtain ⟨C₃, c₃, h₃⟩ := hThirdThreshold ce (by omega)
  obtain ⟨C₄, c₄, h₄⟩ := hFourthThreshold ce (by omega)
  refine ⟨max (max C₁ C₂) (max C₃ C₄), max (max (max c₁ c₂) (max c₃ c₄)) 4000, ?_⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hS β hβ W q q₁ _ _ _ hQSpec hqW hQOneSpec hq₁ y R' D o U δ e₁ Λ e hR' hD0 hDAux
    ho hRadiusPrime hδ he₁ he hΛ hScaleLe6 hUnitNondegenerate hScaledSum4 hwAux7 hLiftComparison hValSub4 affine_height_linear_forms_le_add_const
  have P₁ := h₁ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl logTwoSteps N R hS W q q₁ hQSpec hqW hQOneSpec hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 hDAux ho hRadiusPrime hδ he₁ he hΛ hScaleLe6 hUnitNondegenerate hScaledSum4 hwAux7 hLiftComparison hValSub4 affine_height_linear_forms_le_add_const
  have P₂ := h₂ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl logTwoSteps N R hS W q q₁ hQSpec hqW hQOneSpec hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 hDAux ho hRadiusPrime hδ he₁ he hΛ hScaleLe6 hUnitNondegenerate hScaledSum4 hwAux7 hLiftComparison hValSub4 affine_height_linear_forms_le_add_const
  have P₃ := h₃ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl logTwoSteps N R hS W q q₁ hQSpec hqW hQOneSpec hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 hDAux ho hRadiusPrime hδ he₁ he hΛ hScaleLe6 hUnitNondegenerate hScaledSum4 hwAux7 hLiftComparison hValSub4 affine_height_linear_forms_le_add_const
  have P₄ := h₄ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl logTwoSteps N R hS W q q₁ hQSpec hqW hQOneSpec hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 hDAux ho hRadiusPrime hδ he₁ he hΛ hScaleLe6 hUnitNondegenerate hScaledSum4 hwAux7 hLiftComparison hValSub4 affine_height_linear_forms_le_add_const
  have hκ : 0 < κ := by
    rw [hS.hKeyEq]
    exact Nat.ceil_pos.2 (pow_pos (inv_pos.2 hS.ε_pos) 2)
  have hM : 0 < Real.sqrt (Fintype.card (CoordIndex2 κ m)) :=
    Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos_iff.2 ⟨((⟨0, hκ⟩ : Fin κ), (0 : Fin (m + 1)))⟩)
  have hThetaGeOne : (1 : ℝ) ≤ Θ := by linarith [hS.theta_ge_hundred]
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hLogNNonneg : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by
    simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
  have h4 : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc : Θ ^ (4000 : ℝ) ≤ sc.T := by
      have h' : Θ ^ (4000 : ℝ) ≤ Θ ^ ((max (max (max c₁ c₂) (max c₃ c₄)) 4000 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hThetaGeOne (by exact_mod_cast (le_max_right _ _))
      rw [Real.rpow_natCast] at h'
      exact le_trans h' hS.hThetaPowBound
    calc Θ ^ 4 = (Θ ^ (4000 : ℝ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_mul (by linarith), show (4000 : ℝ) * (1 / 1000) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hThetaNonneg _) hc (by norm_num)
  have hLogProductLeTRpow : Real.log (∏ _α : CoordIndex2 κ m, (N : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
    have hKappaLeTheta2 : (κ : ℝ) ≤ Θ := hS.hKappaLeTheta
    have hMSuccLeTwoTheta : (m : ℝ) + 1 ≤ 2 * Θ := by linarith [hS.hmLeTheta2]
    have h3 : 0 ≤ Θ ^ 3 := pow_nonneg hThetaNonneg 3
    calc (κ : ℝ) * (m + 1) * Real.log N ≤ Θ * (2 * Θ) * Θ := by
          apply mul_le_mul _ hS.hNLeTwoTheta hLogNNonneg (mul_nonneg hThetaNonneg (by linarith))
          exact mul_le_mul hKappaLeTheta2 hMSuccLeTwoTheta (by positivity) hThetaNonneg
      _ ≤ Θ ^ 4 := by
          rw [show Θ * (2 * Θ) * Θ = 2 * Θ ^ 3 by ring, show Θ ^ 4 = Θ * Θ ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith [hS.theta_ge_hundred]) h3
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h4
  have hYScaleSpec : AsympMonotone (restrict2 1 (fun _ : CoordIndex2 κ m => q) y) (sc.T ^ (1 / 1000 : ℝ)) 2 0 := by
    have := asympMonotone_restrict (q' := fun _ : CoordIndex2 κ m => q) 1 y hLogProductLeTRpow
    rwa [NNReal.coe_one, mul_one] at this
  refine ⟨{
    scaleBound2 := fun α j k => bandBlockWeight_le_mul_diff hS.m_pos α.2 j k
    depthBound := fun α j k => bandBlockWeight_le_extended hS.hη (-(kl : ℤ)) m α.2 j k
    componentBound := fun α j k hk => bandBlockWeight_eq_zero_of_not_mem hk m α.2 j
    joinBound := fun α j k hk => bandBlockWeight_eq_blockVector (band_mem_of_inner_band hS.hη hS.eta_le_one_div_fifty hβ hk) m α.2 j
    y := restrict2 1 (fun _ : CoordIndex2 κ m => q) y
    rat := P₁
    norm_le_of_boundedBy := P₂
    abv := P₃
    upper := fun ζ₁ hG => by
      rw [div_mul_cancel₀ _ hM.ne']
      exact P₄ ζ₁ hG
    mod := hYScaleSpec
    qBound2 := hQOneSpec }, rfl⟩

end ZetaTheory.Base
