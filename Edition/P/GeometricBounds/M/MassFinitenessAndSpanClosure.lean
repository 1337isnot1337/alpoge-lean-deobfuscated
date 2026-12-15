/- Reading edition
Establishes monotonicity, scaling and measurability for the fiberwise mass integral,
proves finiteness of the exponentially weighted mass, and shows the weighted function sets
are already closed under linear span.
-/

import P.GeometricBounds.T.TopologyOfFiniteCoverDomains
import P.GeometricBounds.F.FiniteCoverMassAndRepresentingMeasure

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace MeasureSpanProof

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

omit [TopologicalSpace X] in
private theorem mass_mono {g h : X → ℝ≥0∞} (hle : ∀ x, g x ≤ h x) : U.mass2 g ≤ U.mass2 h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hle x

omit [TopologicalSpace X] in
private theorem mass_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) (g : X → ℝ≥0∞) :
    U.mass2 (fun x => c * g x) = c * U.mass2 g := by
  simp only [BranchedDomain.mass2, ENNReal.tsum_mul_left]
  exact lintegral_const_mul' _ _ hc

private theorem enorm_add_sq_le_two_mul (a b : ℂ) : ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h : ‖a + b‖₊ ^ 2 ≤ 2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) :=
    (pow_le_pow_left₀ zero_le (nnnorm_add_le a b) 2).trans add_sq_le
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h

private theorem measurable_weighted_norm_sq (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {w : X → ℝ≥0∞} (hw : ContinuousOn w U.Ω) {f : X → ℂ} (hf : U.IsRegularAlong f) :
    Measurable (U.Ω.domRestrict fun x => ‖f x‖ₑ ^ 2 * w x) :=
  (((sh n X U hU).2.2.2.2.2.1 f hf).domRestrict.measurable.enorm.pow_const 2).mul hw.domRestrict.measurable

theorem span_regular_functions_eq (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) {w : X → ℝ≥0∞} (hw : ContinuousOn w U.Ω) :
    (Submodule.span ℂ (U.weightedBergmanSpace w) : Set (X → ℂ)) = U.weightedBergmanSpace w := by
  borelize ↥U.Ω
  refine Subset.antisymm (fun f hf => ?_) Submodule.subset_span
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨holomorphic_const 0, fun _ _ => rfl, by simp [BranchedDomain.mass2]⟩
  | add f g _ _ hf hg =>
    refine ⟨holomorphic_add hf.1 hg.1, fun x hx => by simp [hf.2.1 x hx, hg.2.1 x hx], ?_⟩
    calc U.mass2 (fun x => ‖(f + g) x‖ₑ ^ 2 * w x)
        ≤ U.mass2 (fun x => 2 * (‖f x‖ₑ ^ 2 * w x + ‖g x‖ₑ ^ 2 * w x)) := mass_mono fun x => by
          rw [← add_mul, ← mul_assoc]
          exact mul_le_mul_left (enorm_add_sq_le_two_mul _ _) _
      _ = 2 * (U.mass2 (fun x => ‖f x‖ₑ ^ 2 * w x) + U.mass2 fun x => ‖g x‖ₑ ^ 2 * w x) := by
          rw [mass_const_mul ENNReal.ofNat_ne_top]
          simp only [BranchedDomain.mass2, ENNReal.tsum_add]
          rw [lintegral_add_left (measurable_fiber_tsum sh hU (measurable_weighted_norm_sq sh hU hw hf.1))]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2 ⟨hf.2.2, hg.2.2⟩)
  | smul c f _ hf =>
    refine ⟨holomorphic_mul (holomorphic_const c) hf.1, fun x hx => by simp [hf.2.1 x hx], ?_⟩
    have hc : ‖c‖ₑ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
    simp only [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow, mul_assoc]
    rw [mass_const_mul hc]
    exact ENNReal.mul_lt_top hc.lt_top hf.2.2

theorem span_sectionSpace_eq (φ : X → ℝ) : (Submodule.span ℂ (U.boundedStepPoints φ) : Set (X → ℂ)) = U.boundedStepPoints φ := by
  refine Subset.antisymm (fun f hf => ?_) Submodule.subset_span
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨holomorphic_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨hf, hVanish70, C, hC⟩ := hf
    obtain ⟨hg, hg0, D, hD⟩ := hg
    refine ⟨holomorphic_add hf hg, fun x hx => by simp [hVanish70 x hx, hg0 x hx], 2 * (C + D), fun x hx => ?_⟩
    calc ‖(f + g) x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2) := add_sq_le
      _ ≤ 2 * (C + D) * Real.exp (φ x) := by linarith [hC x hx, hD x hx]
  | smul c f _ hf =>
    obtain ⟨hf, hVanish70, C, hC⟩ := hf
    refine ⟨holomorphic_mul (holomorphic_const c) hf, fun x hx => by simp [hVanish70 x hx], ‖c‖ ^ 2 * C, fun x hx => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x hx) (sq_nonneg _)

theorem mass_exp_neg_alpha_lt_top (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) :
    U.mass2 (fun x => ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * U.α x)))) < ⊤ := by
  have hr : (Module.finrank ℝ (ComplexVec n) : ℝ) < 2 * (n + 1) := by
    have : Module.finrank ℝ (ComplexVec n) = n * 2 := by simp [Module.finrank_pi_fintype]
    rw [this]
    push_cast
    linarith
  have hint := (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (ComplexVec n))) hr).lintegral_lt_top
  refine lt_of_le_of_lt (mass_mono fun x => ?_) ((mass_pull_le_degree_mul_lintegral sh hU _).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hint))
  refine ENNReal.ofReal_le_ofReal ?_
  rw [BranchedDomain.α, ← neg_mul, mul_comm, ← Real.rpow_def_of_pos (one_add_sum_norm_sq_pos _),
    show -(2 * (n + 1 : ℝ)) / 2 = -(n + 1) by ring]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 (by positivity))
  linarith [norm_sq_le_sum_norm_sq2 (U.p x)]

end MeasureSpanProof

open MeasureSpanProof in
theorem measure_and_span_facts_holds : MeasureAndSpanFromChartFacts := by
  intro sh n X _ U hU
  refine ⟨⟨t2Space_of_finite_cover hU, secondCountable_of_finite_cover sh hU, locallyCompact_of_finite_cover hU, ?_⟩,
    fun w hw => span_regular_functions_eq sh hU hw, span_sectionSpace_eq, mass_exp_neg_alpha_lt_top sh hU⟩
  intro _ _
  obtain ⟨μ, hμ⟩ := exists_measure_mass_eq_lintegral sh hU
  exact ⟨μ, locallyFiniteMeasure_of_mass_eq sh hU hμ, isOpenPosMeasure_of_mass_eq sh hU hμ,
    fun g hg => ⟨measurable_fiber_tsum sh hU hg, hμ g hg⟩⟩

end ArithmeticCore.MilnorWood2.ChartCover2
