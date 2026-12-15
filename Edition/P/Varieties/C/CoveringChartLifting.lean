/- Reading edition
Derives from the core axioms that a continuous surjective covering projection lifts charts
locally, with preimages of chart points bijectively parameterized by lifted inverse
charts.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework
import P.Varieties.F.FiniteCoverChartsAndFibers

noncomputable section
open Filter Topology
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

theorem covering_chart_lifting : ChartAnalysisLaws → CyclicCoverIsCovering := by
  intro _ n a Z Γ Y π Ω v
  have ex : ∀ (c : ComplexChart n Z.M) y, π y ∈ c.source → ∃ c', y ∈ c'.source ∧ IsChartLift π c' c := fun c y m => flatCharts.exists_lifted_chart (v.exists_holomorphic_chart_of_graph_projection y) (mem_chart_source _ y) m
  have fb := fun x => flatCharts.eval2 (π := π) (x := x) v.compat15.1 (v.compat15.2 x).1 (fun y e => (v.pow y).trans (congrArg Γ e)) (v.bij x)
  have ho : ∀ c' (c : ComplexChart n Z.M), IsChartLift π c' c → IsHolomorphicChart c → IsHolomorphicChart c' := fun c' c h k y₀ y m => by
    obtain ⟨p, q⟩ := k (π y₀) (π y) ⟨(h y m.1).1, (v.exists_holomorphic_chart_of_graph_projection y₀ y m.2).1⟩
    rw [← (h y m.1).2] at p
    rw [← (v.exists_holomorphic_chart_of_graph_projection y₀ y m.2).2] at q
    exact ⟨p.congr_of_eventuallyEq (flatCharts.chart_transition_eventuallyEq h (v.exists_holomorphic_chart_of_graph_projection y₀) m.1 m.2), q.congr_of_eventuallyEq (flatCharts.chart_transition_eventuallyEq (v.exists_holomorphic_chart_of_graph_projection y₀) h m.2 m.1)⟩
  have tg : ∀ c' (c : ComplexChart n Z.M), IsChartLift π c' c → ∀ z ∈ c'.target, z ∈ c.target ∧ π (c'.symm z) = c.symm z ∧ toP c' z = toP c z ∧ fromChartDeriv c' z = fromChartDeriv c z := fun c' c h z m => by
    obtain ⟨p, q⟩ := flatCharts.mem_target_and_proj_symm h m
    have a1 := (flatCharts.chart_transition_eventuallyEq h (v.exists_holomorphic_chart_of_graph_projection _) (c'.map_target m) (mem_chart_source _ _)).fderiv_eq (𝕜 := ℝ)
    have a2 := (flatCharts.chart_transition_eventuallyEq (v.exists_holomorphic_chart_of_graph_projection _) h (mem_chart_source _ _) (c'.map_target m)).fderiv_eq (𝕜 := ℝ)
    rw [c'.right_inv m] at a1
    refine ⟨p, q, ?_, ?_⟩
    · rw [toP, toP, ← q]
      exact a1
    · rw [fromChartDeriv, fromChartDeriv, ← q, ← (v.exists_holomorphic_chart_of_graph_projection _ _ (mem_chart_source _ (c'.symm z))).2]
      exact a2
  have nb : ∀ (c' : ComplexChart n Y.M), ∀ y ∈ c'.source, ∀ᶠ z in 𝓝 (c' y), z ∈ c'.target := fun c' y m => c'.open_target.mem_nhds (c'.map_source m)
  have li : ∀ c' (c : ComplexChart n Z.M), IsChartLift π c' c → ∀ μ W W', ∀ y ∈ c'.source, W' =ᶠ[𝓝 (c' y)] W → IsLocalRepresentative μ c W (π y) → IsLocalRepresentative (μ ∘ π) c' W' y := fun c' c h μ W W' y m e k => by
    refine ⟨ho c' c h k.1, m, ?_⟩
    have w := k.2.2
    rw [← (h y m).2] at w
    filter_upwards [w, nb c' y m, e.eventuallyEq_nhds] with z p q r
    obtain ⟨-, t1, t2, hCompEq18⟩ := tg c' c h z q
    refine ⟨p.1.congr_of_eventuallyEq r, ?_⟩
    rw [r.fderiv_eq, ← p.2, chartEndo, chartEndo, t2, hCompEq18, Function.comp_apply, t1]
  refine ⟨continuous_iff_continuousAt.2 fun y => flatCharts.continuousAt_projection (v.exists_holomorphic_chart_of_graph_projection y) (mem_chart_source _ y), fun x => (fb x).elim fun f p => ⟨f ⟨0, v.compat15.1⟩, p.1 (Set.mem_univ _)⟩, ex,
    fun c' c h => ⟨ho c' c h, tg c' c h, fun μ W y m => li c' c h μ W W y m EventuallyEq.rfl⟩, fun μ => ⟨fun k y => ?_, fun ⟨w, k⟩ => ⟨w ∘ π, fun y => ?_⟩, fun k y => ?_⟩,
    fun c x m => flatCharts.exists_local_sheets_of_covering fb (ex c) m⟩
  · obtain ⟨c, W, p⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    exact ⟨c', W, li c' c h μ W W y m EventuallyEq.rfl p⟩
  · obtain ⟨c, p⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    refine ⟨c', li c' c h μ _ _ y m ((nb c' y m).mono fun z q => ?_) p⟩
    obtain ⟨-, t1, -, hCompEq18⟩ := tg c' c h z q
    rw [chartVector, chartVector, hCompEq18, Function.comp_apply, t1]
  · obtain ⟨c, W, θ, φ, p, q, r⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    have e : ∀ᶠ z in 𝓝 (c' y), chartMetric Y.g c' z = chartMetric Z.g c z := (nb c' y m).mono fun z u => by
      obtain ⟨-, t1, t2, -⟩ := tg c' c h z u
      rw [chartMetric, chartMetric, t2, v.g, t1]
    rw [← (h y m).2] at q r
    refine ⟨c', W, θ, φ, li c' c h μ W W y m EventuallyEq.rfl p, (e.and q).mono fun z u => ?_, (e.and r).mono fun z u => ?_⟩
    · rw [u.1]
      exact u.2
    · rw [u.1]
      exact u.2

end ProjectiveVarieties2.OperatorModel
