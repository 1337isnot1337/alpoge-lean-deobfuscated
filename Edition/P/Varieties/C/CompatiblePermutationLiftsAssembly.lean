/- Reading edition
Combines field extension height inputs with chart localization properties to prove that
compatible lifts exist between holomorphic charts on the same manifold.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.H.HolomorphicChartDerivatives

open Filter Topology
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel

theorem compatible_lifts_of_chart_inputs : BaseLaws2 → HolomorphicChartLaws → ChartTransitionCompatibility := by
  intro L cl n Z
  obtain ⟨h1, -, -, h3, -⟩ := cl n Z
  have h4 := fun (c c' : ComplexChart n Z.M) (a : IsHolomorphicChart c) (b : IsHolomorphicChart c') => h3 c c' (h1 c a).1 (h1 c' b).1
  have G := L.hGNonneg8 n
  have hTransSmooth : ∀ c c' : ComplexChart n Z.M, IsHolomorphicChart c → IsHolomorphicChart c' → ∀ x ∈ c.source ∩ c'.source, ContDiffAt ℂ ∞ (c' ∘ c.symm) (c x) := fun c c' a b x hx => by
    have o := c.isOpen_inter_preimage_symm c'.open_source
    refine (L.hEstimate14 _ _ (c' ∘ c.symm) _ o fun y hy => ?_).contDiffAt (o.mem_nhds ⟨c.map_source hx.1, ?_⟩)
    · have := ((h4 c c' a b (c.symm y) ⟨c.map_target hy.1, hy.2⟩).2.2.2.2.2 a b).1
      rw [c.right_inv hy.1] at this
      exact this.differentiableWithinAt
    · rw [Set.mem_preimage, c.left_inv hx.1]
      exact hx.2
  have nb : ∀ c c' : ComplexChart n Z.M, ∀ x ∈ c.source ∩ c'.source, ∀ p : E n → Prop, (∀ᶠ y in 𝓝 (c x), p y) →
      ∀ᶠ y in 𝓝 (c' x), ∃ x' ∈ c.source ∩ c'.source, y = c' x' ∧ p (c x') := fun c c' x hx p h => by
    rw [← c'.map_nhds_eq hx.2, eventually_map]
    filter_upwards [(c.open_source.inter c'.open_source).mem_nhds hx, (c.continuousAt hx.1).eventually h] with x' u v using ⟨x', u, rfl, v⟩
  intro c c' x a b hx hx'
  have one : ∀ μ W, IsLocalRepresentative μ c W x → IsLocalRepresentative μ c' (fun y => translateWitt c c' (c (c'.symm y)) (W (c (c'.symm y)))) x := fun μ W l => by
    refine ⟨b, hx', (nb c c' x ⟨hx, hx'⟩ _ l.2.2).mono ?_⟩
    rintro _ ⟨x', m, rfl, hChartDeriv, hSpec⟩
    have k := h4 c c' a b x' m
    have k' := h4 c' c b a x' ⟨m.2, m.1⟩
    obtain ⟨s, T, hCompDeriv, hCompSpec⟩ := HolomorphicChartDerivatives.fderiv_transport_decomposition (hTransSmooth c c' a b x' m) hChartDeriv k'.1 (congrArg c (c'.left_inv m.2))
    refine ⟨s, Eq.trans ?_ (congrArg complexLinearPart3 hCompSpec).symm⟩
    have r : chartEndo μ c' (c' x') = (translateWitt c c' (c x') ∘L chartEndo μ c (c x')) ∘L translateWitt c' c (c' x') := by
      rw [chartEndo, chartEndo, c.left_inv m.1, c'.left_inv m.2, k.2.2.2.1, k'.2.2.1]
      rfl
    have hFwd := fun X => ((G.1 _ (k.2.2.2.2.2 a b).2).2.2.2.1 X).1
    have hBwd := fun X => ((G.1 _ (k'.2.2.2.2.2 b a).2).2.2.2.1 X).2
    show _ = complexLinearPart3 (((1 : ℂ) • T + translateWitt c c' (c x') ∘L fderiv ℝ W (c x')) ∘L translateWitt c' c (c' x'))
    rw [r, hBwd, hBwd, (G.2.2 1 T _).1, (G.1 T hCompDeriv).2.2.2.2.1, smul_zero, zero_add, hFwd, hFwd, hSpec]
  refine ⟨one, fun μ w l => ?_, fun Ω t => ?_, ?_⟩
  · have e : chartVector w c' =ᶠ[𝓝 (c' x)] fun y => translateWitt c c' (c (c'.symm y)) (chartVector w c (c (c'.symm y))) := by
      refine (nb c c' x ⟨hx, hx'⟩ (fun _ => True) (.of_forall fun _ => trivial)).mono ?_
      rintro _ ⟨x', m, rfl, -⟩
      show chartVector w c' (c' x') = translateWitt c c' (c (c'.symm (c' x'))) (chartVector w c (c (c'.symm (c' x'))))
      rw [c'.left_inv m.2, chartVector, chartVector, c'.left_inv m.2, c.left_inv m.1, (h4 c c' a b x' m).2.2.2.1]
      rfl
    exact ⟨b, hx', ((one μ _ l).2.2.and e.eventuallyEq_nhds).mono fun y h => ⟨h.1.1.congr_of_eventuallyEq h.2, h.1.2.trans (congrArg complexLinearPart3 h.2.fderiv_eq.symm)⟩⟩
  · obtain ⟨c₁, a₁, m₁, hChartSpec⟩ := t x
    have e : chartDensity Ω c =ᶠ[𝓝 (c x)] fun y => (toMatrix5 (translateWitt c c₁ y)).det * chartDensity Ω c₁ (c₁ (c.symm y)) := by
      refine (nb c₁ c x ⟨m₁, hx⟩ (fun _ => True) (.of_forall fun _ => trivial)).mono ?_
      rintro _ ⟨x', m, rfl, -⟩
      show chartDensity Ω c (c x') = (toMatrix5 (translateWitt c c₁ (c x'))).det * chartDensity Ω c₁ (c₁ (c.symm (c x')))
      rw [c.left_inv m.2, chartDensity, chartDensity, c.left_inv m.2, c₁.left_inv m.1, (h4 c c₁ a a₁ x' ⟨m.2, m.1⟩).2.2.1,
        (G.1 _ ((h1 c₁ a₁).2 _ (c₁.map_source m.1)).1).2.2.1, Matrix.det_mul]
      ring
    refine ((nb c₁ c x ⟨m₁, hx⟩ _ hChartSpec).and e.eventuallyEq_nhds).mono ?_
    rintro _ ⟨⟨x', m, rfl, d⟩, e'⟩
    have d' : DifferentiableAt ℂ (chartDensity Ω c₁ ∘ c₁ ∘ c.symm) (c x') :=
      DifferentiableAt.comp (c x') (by rw [Function.comp_apply, c.left_inv m.2]; exact d) ((h4 c c₁ a a₁ x' ⟨m.2, m.1⟩).2.2.2.2.2 a a₁).1
    exact ((HolomorphicChartDerivatives.differentiableAt_jacobian_det (hTransSmooth c c₁ a a₁ x' ⟨m.2, m.1⟩)).mul d').congr_of_eventuallyEq e'
  · rw [chartMetric, chartMetric, c.left_inv hx, c'.left_inv hx', (h4 c c' a b x ⟨hx, hx'⟩).2.2.1, ((G.1 _ ((h1 c' b).2 _ (c'.map_source hx')).1).2.2.2.2.2 _).1]

end ProjectiveVarieties2.OperatorModel
