/- Reading edition
Shows that each component of a truncated weighted indicator profile on an open admissible
set forms a measurable, bounded, decreasing sequence that vanishes beyond the truncation
level.
-/

module
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.S.ScaledConeTelescoping
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.ProfileDecreasing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)

theorem weighted_profile_decreasing {r n : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : ZetaTheory.ProjectiveLineShells.IsTruncatedAntitone n c) {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ admissibleWindow p) (l : Fin (r + 1)) : ZeroEstimates.IsDecreasingProfile n (ZetaTheory.ProjectiveLineShells.windowProfileFamily2 c U l) := by
  have hg : ∀ μ, indicatorWeight U μ ≤ (p : ℝ≥0) := by
    intro μ
    unfold indicatorWeight
    by_cases h : μ ∈ U
    · rw [Set.indicator_of_mem h, ← NNReal.coe_le_coe, Real.coe_toNNReal']
      exact max_le (hUI h).2.le (by simp)
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  have hmeas : Measurable (indicatorWeight U) := measurable_real_toNNReal.indicator hU.measurableSet
  refine ⟨fun j => hmeas.const_smul (c l j), ⟨c l 0 * (p : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [ZetaTheory.ProjectiveLineShells.windowProfileFamily2, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul' (hc.1 l (Nat.zero_le j)) (hg μ)
  · simp only [ZetaTheory.ProjectiveLineShells.windowProfileFamily2, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc.1 l (Nat.le_succ j)) (by positivity)
  · funext μ
    simp [ZetaTheory.ProjectiveLineShells.windowProfileFamily2, hc.2 l j hj]

theorem mass_zero2 (n : ℕ) : ZeroEstimates.Cone.mass2 p n (fun _ _ => 0) = 0 := by
  simp [ZeroEstimates.Cone.mass2, ZeroEstimates.cut2, logIntegral]

end ZetaTheory.ProjectiveLineShells.ProfileDecreasing
