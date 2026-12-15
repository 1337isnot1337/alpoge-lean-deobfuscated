/- Reading edition
Proves integrability of bounded measurable functions against the logarithmic measure dμ/μ,
linearity of the induced inner product, and a Cauchy–Schwarz inequality for it.
-/

module
public import P.AuxiliaryBounds.C.ConeFiltrationFromWindowPartition

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.WindowPartition.GeneralPosition2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime]

theorem is_finite_measure_log_measure3 : IsFiniteMeasure (logMeasure p) := by
  constructor
  unfold logMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]

theorem integrable_of_bounded {f : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) :
    Integrable (fun μ => (f μ : ℝ)) (logMeasure p) := by
  haveI := is_finite_measure_log_measure3 (p := p)
  obtain ⟨B, hB⟩ := hfb
  refine Integrable.mono' (integrable_const (B : ℝ)) hf.coe_nnreal_real.aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => ?_)
  simpa using hB μ

theorem integrable_mul_of_bounded2 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    Integrable (fun μ => (f μ * g μ : ℝ)) (logMeasure p) := by
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hgb
  have h := integrable_of_bounded (p := p) (hf.mul hg) ⟨A * B, fun μ => mul_le_mul' (hA μ) (hB μ)⟩
  simpa only [Pi.mul_apply, NNReal.coe_mul] using h

theorem logInner_add_sum_smul {κ : Type} (s : Finset κ) (w : κ → ℝ≥0) {h f : ℝ → ℝ≥0} {g : κ → ℝ → ℝ≥0}
    (hh : Measurable h) (hBounded23 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : ∀ q ∈ s, Measurable (g q)) (hgb : ∀ q ∈ s, ∃ B : ℝ≥0, ∀ μ, g q μ ≤ B) :
    weightInner p h (f + ∑ q ∈ s, w q • g q) = weightInner p h f + ∑ q ∈ s, (w q : ℝ) * weightInner p h (g q) := by
  have hi : ∀ q ∈ s, Integrable (fun μ => (w q : ℝ) * ((h μ : ℝ) * (g q μ : ℝ))) (logMeasure p) :=
    fun q hq => (integrable_mul_of_bounded2 hh hBounded23 (hg q hq) (hgb q hq)).const_mul _
  have e : weightInner p h (f + ∑ q ∈ s, w q • g q) =
      ∫ μ, ((h μ : ℝ) * (f μ : ℝ) + ∑ q ∈ s, (w q : ℝ) * ((h μ : ℝ) * (g q μ : ℝ))) ∂logMeasure p := by
    unfold weightInner
    congr 1
    funext μ
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_sum,
      NNReal.coe_mul, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e, integral_add (integrable_mul_of_bounded2 hh hBounded23 hf hfb) (integrable_finset_sum s hi),
    integral_finset_sum s hi]
  congr 1
  exact Finset.sum_congr rfl fun q _ => integral_const_mul _ _

theorem logInner_cauchy_schwarz {f g : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : weightInner p f g ≤ √(weightInner p f f) * √(weightInner p g g) := by
  haveI := is_finite_measure_log_measure3 (p := p)
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hgb
  have hfMemLp : MemLp (fun μ => (f μ : ℝ)) (ENNReal.ofReal 2) (logMeasure p) :=
    MemLp.of_bound hf.coe_nnreal_real.aestronglyMeasurable (A : ℝ)
      (ae_of_all _ fun μ => by simpa [Real.norm_eq_abs] using hA μ)
  have hgMemLp : MemLp (fun μ => (g μ : ℝ)) (ENNReal.ofReal 2) (logMeasure p) :=
    MemLp.of_bound hg.coe_nnreal_real.aestronglyMeasurable (B : ℝ)
      (ae_of_all _ fun μ => by simpa [Real.norm_eq_abs] using hB μ)
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun μ => NNReal.coe_nonneg (f μ)) (ae_of_all _ fun μ => NNReal.coe_nonneg (g μ)) hfMemLp hgMemLp
  have e : ∀ γ : ℝ → ℝ≥0, (∫ μ, (γ μ : ℝ) ^ (2 : ℝ) ∂logMeasure p) ^ (1 / (2 : ℝ)) = √(weightInner p γ γ) := by
    intro γ
    rw [Real.sqrt_eq_rpow]
    congr 1
    unfold weightInner
    congr 1
    funext μ
    rw [Real.rpow_two, _root_.sq]
  rw [e f, e g] at key
  exact key

end ZeroEstimates.Cone.WindowPartition.GeneralPosition2
