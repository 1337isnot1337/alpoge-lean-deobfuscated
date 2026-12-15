/- Reading edition
Uses the core axioms and the chart-lifting properties of a covering projection to show
that a measure property holding for the pullback measure on the cover also holds
downstairs.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework
import P.Varieties.A.AveragedDerivativeComplexParts

set_option autoImplicit false

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel

theorem property_descends_along_covering : ChartAnalysisLaws → CyclicCoverIsCovering → trivialityDescendsFromCover := by
  intro _ hL n a Z Γ Y π Ω hc μ hT
  obtain ⟨w', f', hT⟩ := hT
  obtain ⟨-, -, -, hU, -, hS⟩ := hL n a Z Γ Y π Ω hc
  refine ⟨fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, w' y, fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, f' y, fun c x hxMem hx => ?_⟩
  obtain ⟨c', up, ev⟩ := hS c x hx
  have t0 : ∀ i, c x ∈ (c' i).target := ev.self_of_nhds.1
  have U := fun i => (hU (c' i) c (up i)).2.1
  have H : ∀ i, (∀ᶠ z in 𝓝 (c x), ContDiffAt ℝ ∞ (chartVector w' (c' i)) z ∧
      complexLinearPart3 (chartEndo (μ ∘ π) (c' i) z) = complexLinearPart3 (fderiv ℝ (chartVector w' (c' i)) z)) ∧ ContDiffAt ℝ ∞ (f' ∘ (c' i).symm) (c x) ∧
      ∀ k, antiholomorphicPartial k (f' ∘ (c' i).symm) (c x) = ∑ j, chartVector w' (c' i) (c x) j * chartMetric Y.g (c' i) (c x) j k := by
    intro i
    obtain ⟨⟨-, -, h1⟩, h2⟩ := hT (c' i) ((c' i).symm (c x)) ((hU (c' i) c (up i)).1 hxMem) ((c' i).map_target (t0 i))
    rw [(c' i).right_inv (t0 i)] at h1 h2
    exact ⟨h1, h2⟩
  have hwEventually : chartVector (fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, w' y) c =ᶠ[𝓝 (c x)]
      fun z => (a : ℝ)⁻¹ • ∑ i, chartVector w' (c' i) z := by
    filter_upwards [ev] with z hz
    have e : ∀ i, chartVector w' (c' i) z = fromChartDeriv c z (w' ((c' i).symm z)) := fun i => by
      rw [← (U i z (hz.1 i)).2.2.2]
      rfl
    change fromChartDeriv c z ((a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {c.symm z}, w' y) = _
    rw [selection3.eval2 hz.2 w', map_smul, map_sum, Finset.sum_congr rfl fun i _ => e i]
  have hfEventually : ((fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, f' y) ∘ c.symm) =ᶠ[𝓝 (c x)]
      fun z => (a : ℝ)⁻¹ • ∑ i, (f' ∘ (c' i).symm) z := by
    filter_upwards [ev] with z hz
    change (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {c.symm z}, f' y = _
    rw [selection3.eval2 hz.2 f']
    rfl
  have mF := selection3.mean2 _ hfEventually fun i => (H i).2.1
  refine ⟨⟨hxMem, hx, ?_⟩, mF.1, fun k => ?_⟩
  · filter_upwards [ev, hwEventually.eventuallyEq_nhds, eventually_all.2 fun i => (H i).1] with z hz h1 h2
    have m := selection3.mean2 _ h1 fun i => (h2 i).1
    refine ⟨m.1, ?_⟩
    rw [m.2]
    refine selection3.complexPart_average hc.compat15.1 (complexStructure3 n) _ _ fun i => ?_
    obtain ⟨-, u1, hChartMem6, hzLast⟩ := U i z (hz.1 i)
    have e : chartEndo (μ ∘ π) (c' i) z = chartEndo μ c z := by
      simp only [chartEndo, Function.comp_apply, u1, hChartMem6, hzLast]
    have h3 := (h2 i).2
    rw [e] at h3
    exact h3
  · rw [antiholomorphicPartial, mF.2, hwEventually.self_of_nhds]
    refine selection3.dbar_scaled_sum_eq _ _ _ _ _ (fun j => chartMetric Z.g c (c x) j k) fun i => ?_
    obtain ⟨-, u1, hChartMem6, -⟩ := U i _ (t0 i)
    have e : chartMetric Y.g (c' i) (c x) = chartMetric Z.g c (c x) := by
      rw [chartMetric, chartMetric, hc.g, u1, hChartMem6]
    have h3 := (H i).2.2 k
    rw [e] at h3
    exact h3

end ProjectiveVarieties2.OperatorModel
