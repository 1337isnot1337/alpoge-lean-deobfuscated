/- Reading edition
Bounds logarithmic inner products using pointwise product bounds on the admissible window
and proves congruence and left additivity for cut-out functions.
-/

module
public import P.AuxiliaryBounds.C.ConeLayeredDigitSums
public import P.ZeroEstimates.L.LogMeasureTotalMass
public import P.AuxiliaryBounds.P.ProfileStepInterlacingAndExcess
public import P.AuxiliaryBounds.F.FrameAtPrimeNondegeneracy

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.CutOutLogInner
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels

variable {p : ℕ} [Fact p.Prime]

theorem logInner_le_mul_log {f g : ℝ → ℝ≥0} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ μ ∈ admissibleInterval p, (f μ : ℝ) * g μ ≤ B) :
    weightInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p g) ≤ B * Real.log p := by
  haveI := ZeroEstimates.WeightSum.isFiniteMeasure_logMeasure (p := p)
  unfold weightInner
  calc ∫ μ, ((ZeroEstimates.cut2 p f μ : ℝ) * ZeroEstimates.cut2 p g μ) ∂logMeasure p ≤ ∫ _μ, B ∂logMeasure p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) (integrable_const B)
          (Filter.Eventually.of_forall fun μ => ?_)
        simp only [ZeroEstimates.cut2]
        by_cases h : μ ∈ admissibleInterval p
        · simpa [Set.indicator_of_mem h] using hB μ h
        · simp [Set.indicator_of_notMem h, hB0]
    _ = B * Real.log p := by rw [integral_const, smul_eq_mul, ZeroEstimates.WeightSum.logMeasure_real_univ, mul_comm]

theorem gram_le_gram_reduce2 {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ admissibleInterval p, f μ * g μ = f' μ * g' μ) :
    weightInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p g) = weightInner p (ZeroEstimates.cut2 p f') (ZeroEstimates.cut2 p g') := by
  unfold weightInner
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [ZeroEstimates.cut2]
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [Set.indicator_of_notMem hμ]

theorem logInner_cutOut_add_left {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hh : Measurable h) (hHBounded : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) :
    weightInner p (ZeroEstimates.cut2 p (f + g)) (ZeroEstimates.cut2 p h) = weightInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p h) + weightInner p (ZeroEstimates.cut2 p g) (ZeroEstimates.cut2 p h) := by
  unfold weightInner
  rw [← integral_add (ZeroEstimates.Cone.isDecreasingProfile_smul2 (Cone.is_window_weight_cut_out hf hfb).1 (Cone.is_window_weight_cut_out hh hHBounded).1)
    (ZeroEstimates.Cone.isDecreasingProfile_smul2 (Cone.is_window_weight_cut_out hg hgb).1 (Cone.is_window_weight_cut_out hh hHBounded).1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [ZeroEstimates.cut2]
  by_cases hμ : μ ∈ admissibleInterval p
  · simp [Set.indicator_of_mem hμ]; ring
  · simp [Set.indicator_of_notMem hμ]

end ZeroEstimates.CutOutLogInner
