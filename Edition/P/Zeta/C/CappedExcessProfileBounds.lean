/- Reading edition
Computes bounded steps of capped, excess, scaled and averaged grid profiles pointwise, and
shows each operation, including scaling by c ≤ 1 and halving sums, preserves the four-part
bounds predicate.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.I.IntegerGridProfiles

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.DefectVanishesOn.HalfThresholdStage.ProfileOperationBounds

theorem to_bounded_step_min_const (P : WeightSystem) (θ : ℝ≥0) (h η : ℝ) :
    (cappedProfile P θ).toBoundedStep h η = fun j μ => min (P.toBoundedStep h η j μ) θ := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, cappedProfile]
  split_ifs <;> simp

theorem to_bounded_step_sub_const (P : WeightSystem) (θ : ℝ≥0) (h η : ℝ) :
    (profileExcess P θ).toBoundedStep h η = fun j μ => P.toBoundedStep h η j μ - θ := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, profileExcess]
  split_ifs <;> simp

theorem toBoundedStep_scaled (c : ℝ≥0) (P : WeightSystem) (h η : ℝ) : (scaleProfile2 c P).toBoundedStep h η = c • P.toBoundedStep h η := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, scaleProfile2, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem to_bounded_step_half_add (P P' : WeightSystem) (h η : ℝ) :
    (scaleProfile2 (1 / 2) (P + P')).toBoundedStep h η = (1 / 2 : ℝ≥0) • (P.toBoundedStep h η + P'.toBoundedStep h η) := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, scaleProfile2, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

theorem toBoundedStep_half_add_capped (P : WeightSystem) (θ : ℝ≥0) (h η : ℝ) :
    (scaleProfile2 (1 / 2) (P + cappedProfile P θ)).toBoundedStep h η =
      (1 / 2 : ℝ≥0) • (P.toBoundedStep h η + fun j μ => min (P.toBoundedStep h η j μ) θ) := by
  rw [to_bounded_step_half_add, to_bounded_step_min_const]

theorem toBoundedStep_half_add_excess (P : WeightSystem) (θ : ℝ≥0) (h η : ℝ) :
    (scaleProfile2 (1 / 2) (P + profileExcess P θ)).toBoundedStep h η =
      (1 / 2 : ℝ≥0) • (P.toBoundedStep h η + fun j μ => P.toBoundedStep h η j μ - θ) := by
  rw [to_bounded_step_half_add, to_bounded_step_sub_const]

variable {P P' : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ}

theorem withinBounds_cappedProfile (hP : P.withinBounds m k₀ k₁) (θ : ℝ≥0) : (cappedProfile P θ).withinBounds m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · simp only [cappedProfile]
    exact min_le_min (h1 k hjj') le_rfl
  · exact (min_le_left _ _).trans (h2 j k)
  · simp [cappedProfile, h3 j k hj]
  · refine h4 j k fun h0 => hNonzero ?_
    simp [cappedProfile, h0]

theorem withinBounds_profileExcess (hP : P.withinBounds m k₀ k₁) (θ : ℝ≥0) : (profileExcess P θ).withinBounds m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · simp only [profileExcess]
    exact tsub_le_tsub_right (h1 k hjj') θ
  · exact tsub_le_self.trans (h2 j k)
  · simp [profileExcess, h3 j k hj]
  · refine h4 j k fun h0 => hNonzero ?_
    simp [profileExcess, h0]

theorem withinBounds_scaleProfile_of_le_one (hP : P.withinBounds m k₀ k₁) {c : ℝ≥0} (hc : c ≤ 1) : (scaleProfile2 c P).withinBounds m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · simp only [scaleProfile2]
    exact mul_le_mul' le_rfl (h1 k hjj')
  · simp only [scaleProfile2]
    calc c * P j k ≤ 1 * 1 := mul_le_mul' hc (h2 j k)
      _ = 1 := one_mul 1
  · simp [scaleProfile2, h3 j k hj]
  · refine h4 j k fun h0 => hNonzero ?_
    simp [scaleProfile2, h0]

theorem withinBounds_half_add (hP : P.withinBounds m k₀ k₁) (hP' : P'.withinBounds m k₀ k₁) : (scaleProfile2 (1 / 2) (P + P')).withinBounds m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  obtain ⟨hFirst, h2', hTLe, hFour⟩ := hP'
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · simp only [scaleProfile2, Pi.add_apply]
    exact mul_le_mul' le_rfl (add_le_add (h1 k hjj') (hFirst k hjj'))
  · have a1 := h2 j k
    have a2 := h2' j k
    simp only [scaleProfile2, Pi.add_apply]
    rw [← NNReal.coe_le_coe] at a1 a2 ⊢
    push_cast at a1 a2 ⊢
    linarith
  · simp [scaleProfile2, h3 j k hj, hTLe j k hj]
  · by_cases h0 : P j k = 0
    · refine hFour j k fun hPowZero => hNonzero ?_
      simp [scaleProfile2, h0, hPowZero]
    · exact h4 j k h0

end ZetaTheory.DefectVanishesOn.HalfThresholdStage.ProfileOperationBounds
