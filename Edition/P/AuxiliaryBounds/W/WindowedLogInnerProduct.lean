/- Reading edition
Studies the logarithmic inner product of window-cut weights, proving measurability of the
window, a bound by B log p, dependence only on pointwise products, additivity and
homogeneity.
-/

module
public import P.AuxiliaryBounds.L.LayeredConeProfilesAndPairings
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.ZeroEstimates.L.LogMeasureTotalMass
public import P.AuxiliaryBounds.L.LayerProfileNormComputations
public import P.AuxiliaryBounds.M.ModelIntegralProfileIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.LogInnerProduct
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels

variable {p : ℕ} [Fact p.Prime]

private theorem measurableSet_window3 : MeasurableSet (admissibleInterval p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (supportedWeight_intervalIndicator (p := p)).1.1

theorem logInner_le_mul_log {f g : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ ∈ admissibleInterval p, (f μ : ℝ) ≤ B)
    (hg : ∀ μ ∈ admissibleInterval p, (g μ : ℝ) ≤ 1) : weightInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p g) ≤ B * Real.log p := by
  have := ZeroEstimates.WeightSum.isFiniteMeasure_logMeasure (p := p)
  have hc : ∫ _μ, B ∂logMeasure p = B * Real.log p := by
    simp only [integral_const, smul_eq_mul, ZeroEstimates.WeightSum.logMeasure_real_univ]
    ring
  unfold weightInner
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
    have h1 := hf μ hμ
    have h2 := hg μ hμ
    have h3 := NNReal.coe_nonneg (f μ)
    have h4 := NNReal.coe_nonneg (g μ)
    nlinarith
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, hB]

theorem logInner_congr_of_mul_eq {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ admissibleInterval p, (f μ : ℝ) * g μ = f' μ * g' μ) :
    weightInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p g) = weightInner p (ZeroEstimates.cut2 p f') (ZeroEstimates.cut2 p g') := by
  unfold weightInner
  congr 1
  funext μ
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
    exact h μ hμ
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

private theorem integrable_mul_cut_out {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    Integrable (fun μ => ((ZeroEstimates.cut2 p f μ : ℝ) * ZeroEstimates.cut2 p g μ)) (logMeasure p) := by
  have := ZeroEstimates.WeightSum.isFiniteMeasure_logMeasure (p := p)
  obtain ⟨hfBound, hBf⟩ := hfb
  obtain ⟨boundG, hBg⟩ := hgb
  have hm : Measurable fun μ => ((ZeroEstimates.cut2 p f μ : ℝ) * ZeroEstimates.cut2 p g μ) :=
    ((hf.indicator measurableSet_window3).coe_nnreal_real).mul
      ((hg.indicator measurableSet_window3).coe_nnreal_real)
  refine Integrable.of_bound hm.aestronglyMeasurable ((hfBound : ℝ) * boundG) (Filter.Eventually.of_forall fun μ => ?_)
  have h1 : (ZeroEstimates.cut2 p f μ : ℝ) ≤ hfBound := by
    by_cases hμ : μ ∈ admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]; exact_mod_cast hBf μ
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
  have h2 : (ZeroEstimates.cut2 p g μ : ℝ) ≤ boundG := by
    by_cases hμ : μ ∈ admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]; exact_mod_cast hBg μ
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul h1 h2 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

private theorem logInner_add_left3 {f f' g : ℝ → ℝ≥0} (hf : Measurable f) (hf' : Measurable f') (hg : Measurable g)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hFPrimeBdd : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    weightInner p (ZeroEstimates.cut2 p (f + f')) (ZeroEstimates.cut2 p g) =
      weightInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p g) + weightInner p (ZeroEstimates.cut2 p f') (ZeroEstimates.cut2 p g) := by
  unfold weightInner
  rw [← integral_add (integrable_mul_cut_out hf hg hfb hgb) (integrable_mul_cut_out hf' hg hFPrimeBdd hgb)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.add_apply, NNReal.coe_add]
    ring
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

private theorem logInner_smul_left (c : ℝ≥0) (f g : ℝ → ℝ≥0) :
    weightInner p (ZeroEstimates.cut2 p (c • f)) (ZeroEstimates.cut2 p g) = c * weightInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p g) := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

end ZeroEstimates.LogInnerProduct
