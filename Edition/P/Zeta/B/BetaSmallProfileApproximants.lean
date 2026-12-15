/- Reading edition
From the band approximant hypothesis, builds for small β and small step size a family of
weighted approximants whose stacked combination is controlled by a multiple of the square
root of the index count.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.R.RescaledModulusChangeStage
public import P.Zeta.R.RescaledExcessProfileIdentities
public import P.Zeta.R.RescaledModulusWittInputs
public import P.Zeta.R.RescaledModulusUnselectedFactor
public import P.Zeta.R.RescaledModulusStackApproximation
public import P.Zeta.R.RescaledModulusValuationDominance
public import P.Zeta.R.RescaledModulusShiftComparison
public import P.Zeta.R.RescaledModulusAsymptoticMonotonicity
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.P.PathApproximationStability

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem exists_beta_profile_approximants (hH : BandApproximantExists) : ∃ (threshold3 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 0 < β → β ≤ 1 / 500 →
    0 < η → η ≤ 1 / 10000 → 1 ≤ r → HasBandSupport η m g → (∀ α k, overlapsBetaWindow η β k → r ≤ g α k) → k₀ ≤ 0 → (m : ℝ) ≤ sc.n →
    Real.exp (-(k₀ * η)) ≤ Θ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ → Real.log q ≤ Θ →
    1 ≤ R → R ≤ Θ → Nonempty σ₀ → (r : ℝ) ≤ sc.n → Condition = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ const2 → 0 ≤ e → e ≤ 1 → const2 ≤ sc.T ^ (1 / 100 : ℝ) →
    ProfileComparisonData w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2))
      (fun α => auxiliaryBandProfile r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2 em →
    ∃ S : BlockApproximationData w sc h η β r σ₀ q q₁ (fun α => taperedBlockWeight r (g α.1) α.2) k₀ (10 * (D + sc.T ^ c))
        (10 * R + Θ ^ C) (10 * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((r + 1) * Fintype.card (σ₀ × Fin (r + 1)))) (3 * sc.n * Real.log sc.Y) (U - C * r - c * Real.log sc.T)
        (10 * δ + PrimePowerApproximation.lowDigitSum sc 9) (C * δ₁ + C * em + PrimePowerApproximation.lowDigitSum sc 9) Condition (10 * const2 + 300) (10 * em),
      ∃ ζ : ∀ α : σ₀ × Fin (r + 1), CellStableFamily w sc q ((taperedBlockWeight r (g α.1) α.2).toBoundedStep h η),
        (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) ∧
        ControlledApprox S.y (StructuralData.stack fun α => (ζ α).toStructuralData)
          ((10 * e + PrimePowerApproximation.lowDigitSum sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨ceOne, C₁, h₁⟩ := RescaledModulusStage.wittPolynomialInputs_of_stage hH
  obtain ⟨ceTwo, C₂, h₂⟩ := RescaledModulusStage.unselectedFactor_le_of_stage hH
  obtain ⟨ceThree, h₃⟩ := RescaledModulusStage.exists_controlled_stack_approx hH
  obtain ⟨ceFour, C₄, h₄⟩ := RescaledModulusStage.dominatesValuation_of_stage hH
  obtain ⟨ceFive, C₅, h₅⟩ := RescaledModulusStage.shift_comparison_of_stage hH
  obtain ⟨ceSix, h₆⟩ := RescaledModulusStage.asympMonotone_of_stage hH
  refine ⟨ceOne + ceTwo + ceThree + ceFour + ceFive + ceSix, max (max C₁ C₂) (max (max C₄ C₅) 1), le_trans (le_max_right _ _) (le_max_right _ _), fun ce hce => ?_⟩
  obtain ⟨c₁, k₁⟩ := h₁ ce (by omega)
  obtain ⟨c₂, k₂⟩ := h₂ ce (by omega)
  obtain ⟨c₃, k₃⟩ := h₃ ce (by omega)
  obtain ⟨c₄, k₄⟩ := h₄ ce (by omega)
  obtain ⟨cFive, hCFive⟩ := h₅ ce (by omega)
  obtain ⟨c₆, hCSix⟩ := h₆ ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + cFive + c₆, ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ Condition const2 em hS hSt hβ hβ' hη hMCond hr hCondLeft hCondRight hk
    hm hProductLeU hq₁ hqTwo hlq hR₁ hR hNonzero hrn hS3 hWeightBound22 hD hUpsilonDef ho hδ hU₁ hU₂ hδ₁ hem hWeightSum7 he₀ he₁ hΛ Y
  have H : RescaledModulusStage.satisfiesStageHypotheses ce (c₁ + c₂ + c₃ + c₄ + cFive + c₆) Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ Condition const2 em :=
    ⟨hS, hSt, hβ, hβ', hη, hMCond, hr, hCondLeft, hCondRight, hk, hm, hProductLeU, hq₁, hqTwo, hlq, hR₁, hR, hNonzero, hrn, hS3, hWeightBound22, hD, hUpsilonDef,
      ho, hδ, hU₁, hU₂, hδ₁, hem, hWeightSum7, he₀, he₁, hΛ⟩
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hSt.ge
  have hC₁ : C₁ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : C₂ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCFourLeMax : C₄ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hCFiveLeMax : C₅ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨ζ, hζ, hZetaStep⟩ := k₃ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ Condition const2 em H Y
  refine ⟨{
    scaleBound2 := fun α j k => RescaledModulusStage.excessProfile_le_mul_drop r hr (g α.1) α.2 j k
    depthBound := fun α j k => RescaledModulusStage.excessProfile_le_roundingExcess r hη k₀ (g α.1) (fun k hk => hCondLeft.2 α.1 k hk) α.2 j k
    componentBound := fun α j k hk => RescaledModulusStage.excessProfile_eq_zero_off_band r (g α.1) (fun k hk => hCondLeft.2 α.1 k hk) α.2 j k hk
    joinBound := fun α j k hk => RescaledModulusStage.excessProfile_eq_blockVector r hr (g α.1) α.2 j k (hCondRight α.1 k hk)
    y := RescaledModulusStage.rescaledModulusChange q₁ Y.y
    rat := TransferCertificate.pathApprox_mono (k₁ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ Condition const2 em H Y)
      (by have := Real.rpow_le_rpow_of_exponent_le hΘ hC₁; linarith) le_rfl le_rfl
    norm_le_of_boundedBy := le_trans (k₂ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ Condition const2 em H Y)
      (mul_le_mul_of_nonneg_right hC₂ (Real.sqrt_nonneg _))
    abv := ZetaTheory.WeightedStepFiberCompatibility.dominance_mono_upper_error (by
        have := mul_le_mul_of_nonneg_right hCFourLeMax (Nat.cast_nonneg (α := ℝ) r)
        linarith) le_rfl
      (k₄ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ Condition const2 em H Y)
    upper := fun ζ₁ hζ₁ => TransferCertificate.le_mono_error2
      (hCFive _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ Condition const2 em H Y ζ₁ hζ₁) (by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        have h₁' := mul_le_mul_of_nonneg_right hCFiveLeMax hδ₁
        have h₂' := mul_le_mul_of_nonneg_right hCFiveLeMax hem
        linarith)
    mod := hCSix _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ Condition const2 em H Y
    qBound2 := hq₁ }, ζ, hζ, hZetaStep⟩

end ZetaTheory.DefectVanishesOn
