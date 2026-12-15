/- Reading edition
Combines a bounded domain realization, period compatibility and chart topology to produce
local charts, then relates neighbourhood filters and chart analyticity to ordinary
analyticity in chart coordinates.
-/

import P.PureShimura.V.VectorFieldJetsAndConjugationAxioms
import P.PureShimura.A.AutomorphismsAndHolomorphicCharts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.Ab
open Matrix Complex Filter Topology Metric
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
variable {D : Datum2} (c : ThetaCoordinateChange D) {y : Vec2 D.n ℝ} {f : ComplexFunction2 D}

theorem local_charts_exist_of_realization (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) : LocalChartsExist := fun D => by
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  obtain ⟨G, h⟩ := LinearGroup.Ab.survives c hc ce EntrywiseAnalyticAt.P.base_point_mem_domain
  rw [c.op.2.2.2.2] at h
  exact ⟨⟨c, G, h⟩⟩

theorem tendsto_pt_nhdsWithin (h : y ∈ D.X) : Tendsto c.pt (𝓝 (c.cd y)) (𝓝[D.X] y) :=
  let ⟨a, b, _⟩ := c.bij.2 y h
  tendsto_nhdsWithin_iff.2 ⟨(c.hAnalytic2.1 _ a).continuousAt.tendsto.mono_right (congrArg 𝓝 b).le,
    (c.op.1.eventually_mem a).mono fun v hvMem => (c.bij.1 v hvMem).1⟩
theorem eventually_nhdsWithin_iff_chart (h : y ∈ D.X) {p : Vec2 D.n ℝ → Prop} : (∀ᶠ x in 𝓝[D.X] y, p x) ↔ ∀ᶠ v in 𝓝 (c.cd y), p (c.pt v) :=
  ⟨fun a => (tendsto_pt_nhdsWithin c h).eventually a, fun a => (((c.hAnalytic2.2 y h).tendsto.eventually a).and self_mem_nhdsWithin).mono
    fun x b => (congrArg p (c.bij.2 x b.2).2.1).mp b.1⟩
theorem chart_analytic_iff_analyticAt_pt (h : y ∈ D.X) : isChartAnalyticAt D f y ↔ AnalyticAt ℂ (fun v => f (c.pt v)) (c.cd y) := by
  obtain ⟨F, -, hF⟩ := FunctionalTranscendence.BoundedDomainChart.left c
  obtain ⟨a, -, b⟩ := c.bij.2 y h
  exact ⟨fun ⟨φ, p, q⟩ => (p.comp_of_eq (FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends c.B.mulVecLin _) b).congr
      ((((eventually_nhdsWithin_iff_chart c h).1 q).and (c.op.1.eventually_mem a)).mono fun v e => (e.1.trans (congrArg φ (FunctionalTranscendence.BoundedDomainChart.coord_pt_eq_mulVec c e.2))).symm),
    fun p => ⟨fun ξ => f (c.pt (F ξ)), p.comp_of_eq (FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends F _) (hF y h), eventually_mem_nhdsWithin.mono
      fun x e => congrArg f ((congrArg c.pt (hF x e)).trans (c.bij.2 x e).2.1).symm⟩⟩

theorem hermitianDomain2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : E → ℂ} {v : E} (a : AnalyticAt ℂ F v)
    (b : AnalyticAt ℂ G v) (h : ∀ᶠ w in 𝓝 v, F w * G w = 0) : F =ᶠ[𝓝 v] 0 ∨ G =ᶠ[𝓝 v] 0 := by
  obtain ⟨r, p, s⟩ := Metric.mem_nhds_iff.1 (a.eventually_analyticAt.and (b.eventually_analyticAt.and h))
  refine or_iff_not_imp_left.2 fun z => ?_
  obtain ⟨w, hwNot, hwBall⟩ := ((not_eventually.1 z).and_eventually (ball_mem_nhds v p)).exists
  exact (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun u e => (s e).2.1) (convex_ball v r).isPreconnected hwBall
    ((((s hwBall).1.continuousAt.eventually_ne hwNot).and (isOpen_ball.eventually_mem hwBall)).mono
      fun u e => (mul_eq_zero.1 (s e.2).2.2).resolve_left e.1)).eventuallyEq_of_mem (ball_mem_nhds v p)

theorem eq_zero_of_eventually_zero_convex (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) : ChartAnalyticityLaws := fun D f => by
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  obtain ⟨-, -, -, -, m⟩ := hFinMod D c
  refine ⟨(m f).trans ⟨fun a y h => (chart_analytic_iff_analyticAt_pt c h).2 (a _ (c.bij.2 y h).1), fun a v h =>
      (congrArg _ (c.bij.1 v h).2).mp ((chart_analytic_iff_analyticAt_pt c (c.bij.1 v h).1).1 (a _ (c.bij.1 v h).1))⟩, fun y h a => ?_,
    fun g S o p a y h e x hx => ?_⟩
  · have a := (chart_analytic_iff_analyticAt_pt c h).1 a
    exact ⟨(a.continuousAt.comp_continuousWithinAt (c.hAnalytic2.2 y h)).congr (fun x e => congrArg f (c.bij.2 x e).2.1.symm)
        (congrArg f (c.bij.2 y h).2.1.symm),
      (((c.hAnalytic2.2 y h).tendsto.eventually a.eventually_analyticAt).and self_mem_nhdsWithin).mono
        fun x e => (chart_analytic_iff_analyticAt_pt c e.2).2 e.1, fun g b e => (hermitianDomain2 a ((chart_analytic_iff_analyticAt_pt c h).1 b) ((eventually_nhdsWithin_iff_chart c h).1 e)).imp
          (eventually_nhdsWithin_iff_chart c h (p := fun x => f x = 0)).2 (eventually_nhdsWithin_iff_chart c h (p := fun x => g x = 0)).2⟩
  · have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := fun v => f (c.pt v)) (g := fun v => g (c.pt v))
      (by rintro _ ⟨x, b, rfl⟩; exact (chart_analytic_iff_analyticAt_pt c (o x b).1).1 (a x b).1)
      (by rintro _ ⟨x, b, rfl⟩; exact (chart_analytic_iff_analyticAt_pt c (o x b).1).1 (a x b).2)
      (p.image c.cd (c.hAnalytic2.2.mono fun x b => (o x b).1)) ⟨y, h, rfl⟩ ((eventually_nhdsWithin_iff_chart c (o y h).1).1 e) ⟨x, hx, rfl⟩
    simpa only [(c.bij.2 x (o x hx).1).2.1] using this

end PureShimura2.scaleFactor5.Ab
