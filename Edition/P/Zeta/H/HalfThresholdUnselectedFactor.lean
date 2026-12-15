/- Reading edition
Bounds the unselected factor of the half-threshold lift by a uniform constant times the
square root of (m + 1)|σ|.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.H.HalfThresholdLiftStage
public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.T.ThresholdLiftNormBounds
public import P.Zeta.P.PositiveScaleStackEnergyBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.HalfThresholdStage

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem unselected_factor_le_mul_sqrt_card (hH : BandApproximantExists) : ∃ (threshold3 : ℕ) (C : ℝ), ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → WeightSystem)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ Condition const2 em →
    ∀ Y : ProfileComparisonData w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2 em,
    familyNorm (PrimePowerApproximation.thresholdLift (1 / 2) (fun _ : σ => q₂) Y.y) ≤ C * Real.sqrt ((m + 1) * Fintype.card σ) := by
  refine ⟨0, 2, fun ce _ => ⟨0, fun c _ => ?_⟩⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ Condition const2 em H Y
  refine (ThresholdLiftNorms.unselectedFactor_thresholdLift_le (q' := fun _ : σ => q₂) Y.y).trans ?_
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have hT : 1 ≤ sc.T := le_trans (one_le_pow₀ hΘ) H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one_le_pow₀ hT)) H.scale9.hPowLeH
  have hEtaLeOneDivFifty : η ≤ 1 / 50 := le_trans H.step.scaleEta_pos_le_one (by norm_num)
  have hmn : m ≤ sc.n := by exact_mod_cast H.mLeN
  have hs0 : 0 ≤ Real.sqrt ((m + 1) * Fintype.card σ) := Real.sqrt_nonneg _
  by_cases hex : ∃ X : SampleDomain → Box fun _ : σ => q, Uniform2 X
  · obtain ⟨X, hX⟩ := hex
    obtain ⟨ζ, hζ, hN⟩ := Y.controlled_approx_of_same_point
    rw [unselectedFactor_eq_normFromZero _ X hX]
    have h1 := ThresholdLiftNorms.norm_from_zero_le_dist_add (Y.y.Y X) ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X)
    have h2 := hN X hX
    have h3 := PositiveScaleEnergy.positive_scale_stack_norm_sq_le hT hh H.step.hEtaPos7 hEtaLeOneDivFifty hmn H.hAWithin ζ hζ X hX
    have h4 := le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have hc : (Fintype.card σ : ℝ) ≤ (m + 1) * Fintype.card σ := by
      have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith
    have h5 : e * Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) :=
      calc e * Real.sqrt (Fintype.card σ) ≤ 1 * Real.sqrt (Fintype.card σ) :=
            mul_le_mul_of_nonneg_right H.power_bound (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
            rw [one_mul]
            exact Real.sqrt_le_sqrt hc
    linarith
  · have h0 : familyNorm Y.y = 0 := by
      unfold familyNorm
      rw [dif_neg hex]
    rw [h0]
    positivity

end ZetaTheory.DefectVanishesOn.HalfThresholdStage
