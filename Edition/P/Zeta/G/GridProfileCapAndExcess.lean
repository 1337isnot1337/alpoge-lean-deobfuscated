/- Reading edition
Shows that capping a profile and subtracting a threshold with truncation at zero preserve
profile bounds and commute with conversion to bounded steps.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.H.HalfThresholdLiftStage
public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.T.TopScaleGridApproximationCriteria

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.HalfThresholdStage.FifthWeights

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem cap_withinBounds {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) (θ : ℝ≥0) : (cappedProfile P θ).withinBounds m k₀ k₁ := by
  obtain ⟨hanti, hle, hZeroTerm, hsupp⟩ := hP
  refine ⟨fun k i j hij => min_le_min_right _ (hanti k hij), fun j k => (min_le_left _ _).trans (hle j k),
    fun j k hj => by simp [cappedProfile, hZeroTerm j k hj], fun j k hNonzero => hsupp j k ?_⟩
  intro h0
  apply hNonzero
  simp [cappedProfile, h0]

theorem excess_withinBounds {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) (θ : ℝ≥0) : (profileExcess P θ).withinBounds m k₀ k₁ := by
  obtain ⟨hanti, hle, hZeroTerm, hsupp⟩ := hP
  refine ⟨fun k i j hij => tsub_le_tsub_right (hanti k hij) _, fun j k => tsub_le_self.trans (hle j k),
    fun j k hj => by simp [profileExcess, hZeroTerm j k hj], fun j k hNonzero => hsupp j k ?_⟩
  intro h0
  apply hNonzero
  simp [profileExcess, h0]

theorem toBoundedStep_cap (P : WeightSystem) (θ : ℝ≥0) (h η : ℝ) :
    (cappedProfile P θ).toBoundedStep h η = fun j μ => min (P.toBoundedStep h η j μ) θ := by
  funext j μ
  unfold WeightSystem.toBoundedStep cappedProfile
  split_ifs <;> simp

theorem toBoundedStep_excess (P : WeightSystem) (θ : ℝ≥0) (h η : ℝ) :
    (profileExcess P θ).toBoundedStep h η = fun j μ => P.toBoundedStep h η j μ - θ := by
  funext j μ
  unfold WeightSystem.toBoundedStep profileExcess
  split_ifs <;> simp

end ZetaTheory.DefectVanishesOn.HalfThresholdStage.FifthWeights
