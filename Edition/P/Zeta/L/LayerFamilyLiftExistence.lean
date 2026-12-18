/- Reading edition
States existence of constants under which families indexed by layered coordinates admit
lifted approximations, with modulus constraints given by the admissible window and cascade
parameter conditions. Also proves the segment profile identity, which identifies the graded
row profile with the linear stage weights of the modified and extended scaled weights.
-/

module
public import P.Zeta.I.InterpolatedLayerProfiles
public import P.Zeta.W.WeightRescalingDistanceTransfer
public import P.Zeta.C.CascadeSectionBound
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.C.ControlledApproximationStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.averagedWeightProfile

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

theorem exists_layer_lift_bound : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {modulus7 : ℕ} [NeZero modulus7],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    radius3 ≤ Real.log modulus7 → Real.log modulus7 ≤ US →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
      ∃ vanishingFamily : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 (segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)),
        ControlledApprox (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)) (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) vanishingFamily)
          ((shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r))) := by
  obtain ⟨c, hc⟩ := WeightRescalingTransfer.exists_weight_rescaling_bound
  exact ⟨c, fun hN hR hlo hUpper J => hc hN hR hlo hUpper J⟩

theorem graded_flag_segment_profile_eq {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : ParameterSet h η β r k₀) (hr : 1 ≤ r) (i : ℕ) :
    GradedFlag.weightedRowProfile (Φ := Unit) (r := segmentDegree β r) (2 * r : ℝ≥0) (fun b => segmentStepProfile h η β r k₀ i (b.2 : ℕ)) () =
        GridApproximation.linearStageWeights (segmentDegree β r) ((modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i)).toBoundedStep h η)
          ((extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i)).toBoundedStep h η) ∧
      GridApproximation.linearStageWeights (segmentDegree β r) ((modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i)).toBoundedStep h η)
          ((extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i)).toBoundedStep h η) =
        fun l : Fin (segmentDegree β r + 1) => (shiftedLevelCount β r : ℝ≥0) • (averagedWeightProfile h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) (l : ℕ)).toBoundedStep h η := by
  have hr' : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
  have hTwiceRPos : (0 : ℝ≥0) < 2 * r := mul_pos two_pos (lt_of_lt_of_le one_pos hr')
  refine ⟨?_, ?_⟩
  · funext l j μ
    simp only [GradedFlag.weightedRowProfile, segmentStepProfile, interpolatedProfile, GridApproximation.linearStageWeights, Pi.smul_apply, smul_eq_mul, WeightSystem.toBoundedStep]
    split_ifs with hμ
    · have hd : ((segmentDegree β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) hTwiceRPos).ne'
      rw [mul_div_cancel₀ _ hd]
    · simp
  · funext l j μ
    simp only [GridApproximation.linearStageWeights, averagedWeightProfile, WeightSystem.toBoundedStep, Pi.smul_apply, smul_eq_mul]
    split_ifs with hμ
    · have hρ : (shiftedLevelCount β r : ℝ≥0) ≠ 0 := by
        unfold shiftedLevelCount
        exact_mod_cast (by omega : segmentDegree β r + 2 * r ≠ 0)
      rw [mul_div_cancel₀ _ hρ]
    · simp

theorem exists_layer_family_approx : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {modulus7 Q : ℕ} [NeZero modulus7] [NeZero Q],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 → ModulusBounds2 β r sc radius3 US modulus7 Q →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (Φ := Φ) (β := β) (r := r) h η k₀ x).toBoundedStep h η),
      ∃ vanishingFamily : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 (segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)),
        ControlledApprox (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)) (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) vanishingFamily)
            ((shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r))) ∧
          (∀ v : IntegralProjectivePoint, ControlledApprox (coordinateSetoid (Φ := Φ) (β := β) (r := r) v Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
            (StructuralData.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹)
              (GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q) v (2 * r : ℝ≥0) (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) vanishingFamily)))
            (PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r)))) ∧
          ∀ i : Fin 3, HasUniformBoundedApproximation (coordinateSetoid (Φ := Φ) (β := β) (r := r) (some (threePoints i)) Q
            (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)) (sc.G ^ 2) (2 * PrimePowerApproximation.lowDigitSum sc 5) := by
  obtain ⟨c₁, hc₁⟩ := exists_layer_lift_bound
  obtain ⟨c₂, hc₂⟩ := CascadeSections.cascade_sections_bound
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q _ _ hN hR hS J
  obtain ⟨vanishingFamily, hLiftApprox⟩ := hc₁ hN (ScaleConditions2.mono (le_max_left _ _) hR) hS.2.1 hS.2.2.1 J
  refine ⟨vanishingFamily, hLiftApprox, fun v => ?_, hc₂ hN (ScaleConditions2.mono (le_max_right _ _) hR) hS J vanishingFamily hLiftApprox⟩
  have hρ : ((shiftedLevelCount β r : ℕ) : ℝ) ≠ 0 := by
    have : shiftedLevelCount β r ≠ 0 := by
      unfold shiftedLevelCount
      have := hN.one_le_r
      omega
    exact_mod_cast this
  have hn := ControlledApprox.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹) (GradedFlag.controlledApprox_pushed (q' := fun _ : GridParameters Φ β r => Q) v (2 * r : ℝ≥0) hLiftApprox)
  intro X hX
  refine (hn X hX).trans (le_of_eq ?_)
  push_cast
  field_simp

end ZetaTheory.SieveParams.averagedWeightProfile
