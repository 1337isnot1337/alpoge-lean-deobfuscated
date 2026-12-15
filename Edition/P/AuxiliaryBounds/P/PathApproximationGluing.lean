/- Reading edition
Combines two rational points and two path approximations into one rational point close to
their sum, with adjusted height bounded by the sum of inputs minus weighted support sums.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldBoxSumApproximation
public import P.AuxiliaryBounds.L.LocalHeightAdjustmentAndCentering
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.admissibleDefect
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem grid_box_weighted_degree_le {yA yB pA pB Φ₁ Φ₂ : w.W.M.F} {R B B₁ δ E upperA UniformBounds2 : ℝ} (ν : w.LocalPointData)
    (hA : w.IsRat yA R B) (hB : w.IsRat yB R B) (hAdjustedDALe : w.adjustedD ν yA ≤ upperA) (hAdjustedDBLe : w.adjustedD ν yB ≤ UniformBounds2)
    (hDistALe : dist yA pA ≤ E) (hDistBLe : dist yB pB ≤ E) (hPhiOneMomentZero : Φ₁.mean2 = 0) (hPhiTwoMomentZero : Φ₂.mean2 = 0)
    (hΦ₁ : w.PathApproximation Φ₁ R B₁ δ) (hΦ₂ : w.PathApproximation Φ₂ R B₁ δ) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ y : w.W.M.F, w.IsRat y (22 * R + 56) (2 * B + 2 * B₁ + 100 * w.supportedSet * R * Real.log (100 * R / δ)) ∧
      dist y ((pA ⊞₂ (pB ⊞₂ Φ₁)) ⊞₂ Φ₂) ≤ 2 * E + 30 * δ ∧
      w.adjustedD ν y ≤ upperA + UniformBounds2 + 2 * B₁ - weightedSum8 ν Φ₁ - weightedSum8 ν Φ₂ + 100 * w.supportedSet * R * Real.log (100 * R / δ) +
        30 * δ * w.supportWeight ν := by
  obtain ⟨v₁, hv₁, hVOneDist, hVOneBound⟩ :=
    exists_rat_approx_box_add w (S := R + R + 4) (E := δ + 8 * δ) hB hPhiOneMomentZero hΦ₁ hδ hδ1 hR hR rfl rfl
  have hVOneExactApprox : w.PathApproximation v₁ (2 * (R + R + 4)) (w.negativeDegreeIntegral v₁) 0 :=
    ⟨v₁, ⟨hv₁.fin, hv₁.mean, hv₁.range, le_rfl⟩, by simp⟩
  obtain ⟨v₂, hv₂, hVTwoDist, hVTwoBound⟩ :=
    exists_rat_approx_box_add w (S := R + 2 * (R + R + 4) + 4) (E := 0 + 8 * δ) hA hv₁.mean hVOneExactApprox hδ hδ1 hR
      (by linarith) rfl rfl
  obtain ⟨y, hy, hdy, hYBound⟩ :=
    exists_rat_approx_box_add w (S := 2 * (R + 2 * (R + R + 4) + 4) + R + 4) (E := δ + 8 * δ) hv₂ hPhiTwoMomentZero hΦ₂ hδ hδ1
      (by linarith) hR rfl rfl
  have hc : 0 < w.supportedSet := lt_of_lt_of_le (by exact_mod_cast w.card_slotIndex) w.card_index_le_scale
  set Λ := Real.log (100 * R / δ) with hΛ
  have hLambdaNonneg : 0 ≤ Λ := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hLogRatioLeLambda : ∀ T : ℝ, 0 < T → T ≤ 100 * R → Real.log (T / δ) ≤ Λ := fun T hT hT' =>
    Real.log_le_log (div_pos hT hδ) (by gcongr)
  have h₁ : w.supportedSet * (R + R + 4) * Real.log (2 * (R + R + 4) / δ) ≤ w.supportedSet * (R + R + 4) * Λ :=
    mul_le_mul_of_nonneg_left (hLogRatioLeLambda _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have h₂ : w.supportedSet * (R + 2 * (R + R + 4) + 4) * Real.log (2 * (R + 2 * (R + R + 4) + 4) / δ) ≤
      w.supportedSet * (R + 2 * (R + R + 4) + 4) * Λ :=
    mul_le_mul_of_nonneg_left (hLogRatioLeLambda _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have h₃ : w.supportedSet * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) *
        Real.log (2 * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) / δ) ≤
      w.supportedSet * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) * Λ :=
    mul_le_mul_of_nonneg_left (hLogRatioLeLambda _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have hK : 0 ≤ w.supportedSet * Λ * (82 * R - 44) := mul_nonneg (mul_nonneg hc.le hLambdaNonneg) (by linarith)
  refine ⟨y, ⟨hy.fin, hy.mean, ?_, ?_⟩, ?_, ?_⟩
  · convert hy.range using 1
    ring
  · linarith [hy.ht, hv₂.ht, hv₁.ht]
  · have e₁ := MetricCone.dist_box_eq_of_compatible v₂ Φ₂ (pA ⊞₂ (pB ⊞₂ Φ₁)) Φ₂
    have e₂ := dist_triangle v₂ (yA ⊞₂ v₁) (pA ⊞₂ (pB ⊞₂ Φ₁))
    have e₃ := MetricCone.dist_box_eq_of_compatible yA v₁ pA (pB ⊞₂ Φ₁)
    have e₄ := dist_triangle v₁ (yB ⊞₂ Φ₁) (pB ⊞₂ Φ₁)
    have e₅ := MetricCone.dist_box_eq_of_compatible yB Φ₁ pB Φ₁
    have e₆ := dist_triangle y (v₂ ⊞₂ Φ₂) ((pA ⊞₂ (pB ⊞₂ Φ₁)) ⊞₂ Φ₂)
    simp only [dist_self, add_zero] at e₁ e₅
    linarith
  · have hT : 0 ≤ δ * w.supportWeight ν := mul_nonneg hδ.le (ZeroEstimates.Field.Quantitative2.supportWeight_nonneg ν)
    have hd₁ : w.adjustedD ν v₁ = w.negativeDegreeIntegral v₁ - weightedSum8 ν v₁ := rfl
    have k₁ := hVOneBound ν
    have k₂ := hVTwoBound ν
    have k₃ := hYBound ν
    linarith

end ZeroEstimates.Field.Quantitative2.admissibleDefect
