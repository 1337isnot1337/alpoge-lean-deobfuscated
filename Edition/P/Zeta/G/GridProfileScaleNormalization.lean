/- Reading edition
Reduces bounded step profiles and their logarithmic interval counts at positive scale h to
unit scale by dividing the argument by h.
-/

module

public import P.Zeta.P.ProfileSlicingAndMass

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem to_bounded_step_eq_unit_scale (P : WeightSystem) {h : ℝ} (hh : 0 < h) (η : ℝ) (j : ℕ) (μ : ℝ) :
    WeightSystem.toBoundedStep P h η j μ = WeightSystem.toBoundedStep P 1 η j (μ / h) := by
  unfold WeightSystem.toBoundedStep
  rw [div_one]
  by_cases hμ : 0 < μ
  · simp only [hμ, div_pos hμ hh, ↓reduceIte]
  · have hμ' : ¬ 0 < μ / h := fun h' => hμ (by
      have := mul_pos h' hh
      rwa [div_mul_cancel₀ _ hh.ne'] at this)
    simp only [hμ, hμ', ↓reduceIte]

theorem transformed_profile_eq_unit_scale {N k M : ℕ} (f : Fin N → ℤ → ℕ) {h : ℝ} (hh : 0 < h) (η : ℝ) (r : ℕ)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    tiltedProfileWeights (n := k) f h η r h β i j μ = tiltedProfileWeights (n := k) f 1 η r 1 β i j (μ / h) := by
  have e : 2 * (μ / h) / (3 * 1) = 2 * μ / (3 * h) := by
    field_simp
  simp only [tiltedProfileWeights, tiltedStageWeights, profile2, totalIndicatorProfile, Finset.sum_apply, to_bounded_step_eq_unit_scale _ hh, e]

theorem level_count_rescale_eq_unit_scale (t : ℕ → ℝ → ℝ≥0) {h : ℝ} (hh : 0 < h) (η : ℝ) (m : ℕ) :
    fullSliceCount (fun j μ => t j (μ / h)) h η m = fullSliceCount t 1 η m := by
  classical
  funext k'
  unfold fullSliceCount
  congr 1
  apply Finset.filter_congr
  intro j _
  constructor
  · intro H ν h1 h2
    have := H (h * ν) (by rw [one_mul] at h1; exact mul_lt_mul_of_pos_left h1 hh)
      (by rw [one_mul] at h2; exact mul_le_mul_of_nonneg_left h2 hh.le)
    dsimp only at this
    rwa [mul_div_cancel_left₀ _ hh.ne'] at this
  · intro H μ h1 h2
    apply H
    · rw [one_mul, lt_div_iff₀ hh, mul_comm]; exact h1
    · rw [one_mul, div_le_iff₀ hh, mul_comm]; exact h2

end ZetaTheory.GridApproximation
