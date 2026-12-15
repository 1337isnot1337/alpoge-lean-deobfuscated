/- Reading edition
Uses excess profile bounds to control the unselected factor of the rescaled modulus change
by a constant times the square root of (r + 1) times the index count.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.R.RescaledModulusChangeStage
public import P.Zeta.R.RescaledExcessProfileIdentities
public import P.Zeta.R.RescaledModulusStackApproximation
public import P.Zeta.T.ThresholdLiftNormBounds
public import P.Zeta.P.PositiveScaleStackEnergyBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.RescaledModulusStage

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem excessProfile_withinBounds {r : ℕ} {η : ℝ} (hη : 0 < η) (g : ℤ → ℕ)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l : ℕ) :
    (taperedBlockWeight r g l).withinBounds r 0 (MatrixExpBound.topScaleIndex η) := by
  refine ⟨fun k i j hij => ?_, fun j k => excessProfile_le_one r g l j k, fun j k hj => ?_, fun j k hJK => ?_⟩
  · show taperedBlockWeight r g l j k ≤ taperedBlockWeight r g l i k
    unfold taperedBlockWeight
    by_cases h1 : j < g k
    · have h2 : i < g k := lt_of_le_of_lt hij h1
      rw [if_pos h1, if_pos h2]
      apply Real.toNNReal_le_toNNReal
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
      have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
      have hMaxLe3 : max 0 ((l : ℝ) + i + 1 - g k) ≤ max 0 ((l : ℝ) + j + 1 - g k) :=
        max_le_max le_rfl (by linarith)
      linarith
    · rw [if_neg h1]
      exact zero_le
  · show taperedBlockWeight r g l j k = 0
    unfold taperedBlockWeight
    split_ifs
    · rw [Real.toNNReal_eq_zero]
      have hj' : (r : ℝ) ≤ j := by exact_mod_cast hj
      have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have hMaxLe3 := le_max_left 0 ((l : ℝ) + j + 1 - g k)
      exact div_nonpos_iff.2 (Or.inr ⟨by linarith, Nat.cast_nonneg r⟩)
    · rfl
  · have hJLtG : j < g k := by
      by_contra hJLtG
      apply hJK
      unfold taperedBlockWeight
      rw [if_neg hJLtG]
    have hgk : g k ≠ 0 := by omega
    obtain ⟨hlo, hhi⟩ := hg k hgk
    have hKNonneg : 0 ≤ k := by
      by_contra hk
      push_neg at hk
      have hKEtaNeg : (k : ℝ) * η < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hk) hη
      have := Real.exp_lt_exp.2 hKEtaNeg
      rw [Real.exp_zero] at this
      linarith
    refine ⟨hKNonneg, ?_⟩
    have hSuccKEtaLeLog : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
      have := Real.log_le_log (Real.exp_pos _) hhi
      rwa [Real.log_exp] at this
    have hLogStrict : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have hKLtLogDivEta : (k : ℝ) < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    unfold MatrixExpBound.topScaleIndex
    exact Int.cast_lt.mp (lt_of_lt_of_le hKLtLogDivEta (Int.le_ceil _))

theorem unselectedFactor_le_of_stage (hH : BandApproximantExists) : ∃ (threshold3 : ℕ) (C : ℝ), ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ Condition const2 em →
    ∀ Y : ProfileComparisonData w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2))
      (fun α => auxiliaryBandProfile r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2 em,
    familyNorm (rescaledModulusChange q₁ Y.y) ≤ C * Real.sqrt ((r + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by
  obtain ⟨threshold3, hce⟩ := exists_controlled_stack_approx hH
  refine ⟨threshold3, 12, fun ce hCe => ?_⟩
  obtain ⟨c₀, hc⟩ := hce ce hCe
  refine ⟨c₀, fun c hc₀ => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ Condition const2 em H Y
  obtain ⟨ζ, hζ, hN⟩ := hc c hc₀ Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ Condition const2 em H Y
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have hT : 1 ≤ sc.T := le_trans (one_le_pow₀ hΘ) H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one_le_pow₀ hT)) H.scale9.hPowLeH
  have hEtaLeOneFiftieth : η ≤ 1 / 50 := le_trans H.etaLe (by norm_num)
  have hrn : r ≤ sc.n := by exact_mod_cast H.r_le
  have hs0 : 0 ≤ Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  by_cases hex : ∃ X : SampleDomain → Box fun _ : σ₀ × Fin (r + 1) => q, Uniform2 X
  · obtain ⟨X, hX⟩ := hex
    rw [unselectedFactor_eq_normFromZero _ X hX]
    have h1 := ThresholdLiftNorms.norm_from_zero_le_dist_add ((rescaledModulusChange q₁ Y.y).Y X) ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X)
    have h2 := hN X hX
    have h3 := PositiveScaleEnergy.positive_scale_stack_norm_sq_le hT hh H.etaPos hEtaLeOneFiftieth hrn
      (fun α => excessProfile_withinBounds H.etaPos (g α.1) (H.depth.2 α.1) α.2) ζ hζ X hX
    have h4 := le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have hLowDigitSumLeOne : PrimePowerApproximation.lowDigitSum sc 9 ≤ 1 := by
      unfold PrimePowerApproximation.lowDigitSum
      exact Real.rpow_le_one_of_one_le_of_nonpos hT (by rw [neg_nonpos]; positivity)
    have hcM : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ ((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1)) := by
      have : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
    have hSqrtCardLe := Real.sqrt_le_sqrt hcM
    have hSqrtCardNonneg : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
    have h5 : (10 * e + PrimePowerApproximation.lowDigitSum sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) ≤
        11 * Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by
      have hErrorSumLeEleven : 10 * e + PrimePowerApproximation.lowDigitSum sc 9 ≤ 11 := by linarith [H.power_bound]
      calc (10 * e + PrimePowerApproximation.lowDigitSum sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))
          ≤ 11 * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := mul_le_mul_of_nonneg_right hErrorSumLeEleven hSqrtCardNonneg
        _ ≤ 11 * Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by linarith
    linarith
  · have h0 : familyNorm (rescaledModulusChange q₁ Y.y) = 0 := by
      unfold familyNorm
      rw [dif_neg hex]
    rw [h0]
    positivity

end ZetaTheory.DefectVanishesOn.RescaledModulusStage
