/- Reading edition
Proves that linear and tilted stage weights preserve decreasing profiles by bounding the
nonnegative tilt coefficient on the prescribed support interval.
-/

module

public import P.Zeta.S.ShiftedProfileWeights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZetaTheory.GridApproximation.RenamingEquivariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.GridApproximation

theorem is_decreasing_profile_smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) : IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa only [Pi.smul_apply] using (hm m).const_smul t
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · funext μ
    simp [hz m hm']

theorem linear_stage_weights_decreasing {n r : ℕ} {b c : ℕ → ℝ → ℝ≥0} (hb : IsDecreasingProfile n b) (hc : IsDecreasingProfile n c) (i : Fin (r + 1)) :
    IsDecreasingProfile n (linearStageWeights r b c i) := by
  obtain ⟨bSupport2, ⟨B, hB⟩, hWindowBound, hbz⟩ := hb
  obtain ⟨hParamNonneg6, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * B + C, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * b m μ + c m μ
    exact (measurable_const.mul (bSupport2 m)).add (hParamNonneg6 m)
  · simp only [linearStageWeights]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB m μ) (by positivity)) (hC m μ)
  · simp only [linearStageWeights]
    exact add_le_add (mul_le_mul_of_nonneg_left (hWindowBound m μ) (by positivity)) (hcd m μ)
  · funext μ
    simp [linearStageWeights, hbz m hm, hcz m hm]

theorem tilt_coefficient_le_rank {r : ℕ} {a μ : ℝ} (ha : 0 < a) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 2 * a) (i : Fin (r + 1)) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ZetaTheory.ProjectiveLineShells.rho2 r i).toNNReal ≤ (r : ℝ≥0) := by
  rw [Real.toNNReal_le_iff_le_coe]
  push_cast
  have hRatioNonneg : 0 ≤ 2 * μ / (3 * a) := by positivity
  have hRatioLeTwo : 2 * μ / (3 * a) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hICastNonneg : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hir : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  simp only [ZetaTheory.ProjectiveLineShells.rho2]
  nlinarith [mul_nonneg hRatioNonneg (sub_nonneg.2 hir), mul_nonneg (sub_nonneg.2 hRatioLeTwo) hICastNonneg]

theorem tilted_stage_weights_decreasing {n r : ℕ} {a : ℝ} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : IsDecreasingProfile n b)
    (hc : IsDecreasingProfile n c) (hbs : ∀ j μ, b j μ ≠ 0 → 0 ≤ μ ∧ μ ≤ 2 * a) (i : Fin (r + 1)) :
    IsDecreasingProfile n (tiltedStageWeights r a b c i) := by
  obtain ⟨bSupport2, ⟨B, hB⟩, hWindowBound, hbz⟩ := hb
  obtain ⟨hParamNonneg6, ⟨C, hC⟩, hcd, hcz⟩ := hc
  have hWeightedBUpper : ∀ j μ, ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ZetaTheory.ProjectiveLineShells.rho2 r i).toNNReal * b j μ ≤
      (r : ℝ≥0) * B := by
    intro j μ
    by_cases h0 : b j μ = 0
    · simp [h0]
    obtain ⟨hμ0, hμ1⟩ := hbs j μ h0
    exact mul_le_mul' (tilt_coefficient_le_rank ha hμ0 hμ1 i) (hB j μ)
  refine ⟨fun m => ?_, ⟨C + (r : ℝ≥0) * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ => c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ZetaTheory.ProjectiveLineShells.rho2 r i).toNNReal * b m μ
    exact (hParamNonneg6 m).add ((Measurable.real_toNNReal (by fun_prop)).mul (bSupport2 m))
  · simp only [tiltedStageWeights]
    exact add_le_add (hC m μ) (hWeightedBUpper m μ)
  · simp only [tiltedStageWeights]
    exact add_le_add (hcd m μ) (mul_le_mul_of_nonneg_left (hWindowBound m μ) (by positivity))
  · funext μ
    simp [tiltedStageWeights, hbz m hm, hcz m hm]

end ZetaTheory.GridApproximation.RenamingEquivariance
