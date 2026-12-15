/- Reading edition
Proves an algebraic identity equating a rescaled shifted gamma profile derived from a step
family with a linear combination of the bounded step function and its r-multiple.
-/

module
public import P.Zeta.L.LiftedStepFamilyWeights
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.W.WeightTableLayerDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.RampTable

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.GridApproximation

theorem smul_gamma_profile_eq_linear_step {h η β : ℝ} {r : ℕ} {Φ : Type} (hr : 1 ≤ r) (stepFamily : Φ × Fin (r + 1) → WeightSystem)
    (α : Φ × Fin (r + 1)) :
    (Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) * (shiftedLevelCount β r : ℝ≥0)⁻¹) •
        GradedFlag.weightedRowProfile (2 * r : ℝ≥0) (StepFamilyLift.scaledStepFamily2 h η β r stepFamily) α =
      Real.toNNReal (scaledHeight2 h) • linearStageWeights (segmentDegree β r) ((stepFamily α).toBoundedStep h η) (WeightSystem.toBoundedStep (fun j k => (r : ℝ≥0) * stepFamily α j k) h η) := by
  have hρ : (shiftedLevelCount β r : ℝ≥0) ≠ 0 := by
    have : 1 ≤ shiftedLevelCount β r := by unfold shiftedLevelCount; omega
    exact_mod_cast (show shiftedLevelCount β r ≠ 0 by omega)
  have hc : Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) * (shiftedLevelCount β r : ℝ≥0)⁻¹ = Real.toNNReal (scaledHeight2 h) := by
    rw [mul_comm (scaledHeight2 h), Real.toNNReal_mul (by positivity), Real.toNNReal_natCast, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ hρ, one_mul]
  rw [hc]
  congr 1
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((segmentDegree β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  have hle : (l : ℕ) ≤ segmentDegree β r := Nat.lt_succ_iff.mp l.isLt
  simp only [GradedFlag.weightedRowProfile, StepFamilyLift.scaledStepFamily2, StepFamilyLift.shiftedLevelWeight, WeightSystem.toBoundedStep, GridApproximation.linearStageWeights, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [show ((segmentDegree β r - (l : ℕ) + r : ℕ) : ℝ≥0) = ((segmentDegree β r - (l : ℕ) : ℕ) : ℝ≥0) + r by push_cast; ring]
    field_simp
  · simp

end ZetaTheory.SieveParams.RampTable
