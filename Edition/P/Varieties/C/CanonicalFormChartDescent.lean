/- Reading edition
Shows chart Jacobian determinants are nonzero and multiplicative, compares local form
representatives across charts, and uses nonvanishing analytic coefficients to assemble
that forms factor through pullbacks.
-/

import P.Varieties.P.ProjectiveGeometryInputPackage
import P.Varieties.H.HolomorphicPullbackChartLemmas
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties2.OperatorModel.diagonalRestriction2
variable {n : ℕ} {Z X : KahlerManifold n} {ψ : Z.M → X.M} {Ω F : Z.M → ℂ} {c d : ComplexChart n Z.M} {c' d' : ComplexChart n X.M} {z : Z.M} {f g : E n → ℂ}

theorem toP_det_ne_zero (C : ChartAnalysisLaws) (hc : IsHolomorphicChart c) (h : z ∈ c.source) : (toMatrix5 (toP c (c z))).det ≠ 0 := fun e => by
  have p := ((C.D1 n Z).2.2.1 c ((C.D1 n Z).1 c hc).1 _ (c.map_source h)).2.2
  rw [((C.hGNonneg8 n).1 _ (ChartTransfer.toP_complex_linear C hc h)).1, e] at p
  simp at p

theorem det_chart_change_mul (C : ChartAnalysisLaws) (hψ : IsHolomorphicWithJacobianDensity ψ F) (h : Pair ψ c c' z) : (toMatrix5 (chartDerivAt ψ z)).det * (toMatrix5 (toP c (c z))).det =
    (toMatrix5 (toP c' (c' (ψ z)))).det * (toMatrix5 (fderiv ℝ (chartLocalRep ψ c c') (c z))).det := by
  rw [← Matrix.det_mul, ← Matrix.det_mul, ← ((C.hGNonneg8 n).1 _ (ChartTransfer.local_derivative_complex_linear C hψ z)).2.2.1, ← ((C.hGNonneg8 n).1 _ (ChartTransfer.toP_complex_linear C h.2.1 h.2.2.2)).2.2.1,
    ChartTransfer.transport_formula C hψ h]

def Datum2 (ψ : Z.M → X.M) (Ω : Z.M → ℂ) (c : ComplexChart n Z.M) (c' : ComplexChart n X.M) (f : E n → ℂ) (x : Z.M) : Prop :=
  Pair ψ c c' x ∧ DifferentiableAt ℂ f (c x) ∧ (toMatrix5 (toP c' (c' (ψ x)))).det * Ω x = f (c x) * (toMatrix5 (chartDerivAt ψ x)).det

theorem density_ratio_transfer (C : ChartAnalysisLaws) (hψ : Continuous ψ) (h : ∀ᶠ x in 𝓝 z, Datum2 ψ Ω c c' f x) (k : ∀ᶠ x in 𝓝 z, Datum2 ψ Ω d d' g x)
    (fr : ¬ ∀ᶠ x in 𝓝 z, (toMatrix5 (chartDerivAt ψ x)).det = 0) :
    (toMatrix5 (toP c' (c' (ψ z)))).det * (g (d z) / (toMatrix5 (toP d' (d' (ψ z)))).det) = f (c z) := by
  obtain ⟨p, pf, -⟩ := h.self_of_nhds
  obtain ⟨q, hq, -⟩ := k.self_of_nhds
  have h2 : IsHolomorphicNear (d' ∘ c'.symm) (c' (ψ z)) := ChartTransfer.locally_holomorphic_of_chart_eventually p.2.2.2 (by
    filter_upwards [c'.open_source.mem_nhds p.2.2.2, d'.open_source.mem_nhds q.2.2.2] with x h3 h4
    exact (ChartTransfer.comp_chartTransition_eq C p.2.1 q.2.1 h3 h4).1)
  have t1 : ContinuousAt (fun x => (toMatrix5 (translateWitt c' d' (c' (ψ x)))).det * g (d x)) z :=
    (ContinuousAt.comp (f := fun x => c' (ψ x)) (ChartTransfer.regular_of_holomorphic_transition C h2).continuousAt ((c'.continuousAt p.2.2.2).comp hψ.continuousAt)).mul
      (hq.continuousAt.comp (d.continuousAt q.2.2.1))
  have t2 : ContinuousAt (fun x => f (c x)) z := pf.continuousAt.comp (c.continuousAt p.2.2.1)
  have e := tendsto_nhds_unique_of_frequently_eq t1 t2 (((not_eventually.1 fr).and_eventually (h.and k)).mono fun x ⟨a, b, b'⟩ => by
    refine mul_right_cancel₀ a ?_
    rw [← b.2.2, mul_assoc, ← b'.2.2, (ChartTransfer.comp_chartTransition_eq C p.2.1 q.2.1 b.1.2.2.2 b'.1.2.2.2).2]
    ring)
  have := toP_det_ne_zero C q.2.1 q.2.2.2
  rw [(ChartTransfer.comp_chartTransition_eq C p.2.1 q.2.1 p.2.2.2 q.2.2.2).2]
  refine Eq.trans ?_ e
  field_simp

theorem eventually_not_eventually_zero (a : AnalyticAt ℂ f (c z)) (hz : z ∈ c.source) (h : ¬ ∀ᶠ x in 𝓝 z, f (c x) = 0) :
    ∀ᶠ x in 𝓝 z, x ∈ c.source → ¬ ∀ᶠ x' in 𝓝 x, f (c x') = 0 := by
  obtain ⟨ε, e0, hb⟩ := Metric.eventually_nhds_iff_ball.1 a.eventually_analyticAt
  filter_upwards [(c.continuousAt hz).preimage_mem_nhds (Metric.ball_mem_nhds _ e0)] with x hx xs q
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := Metric.ball (c z) ε) hb (convex_ball _ _).isPreconnected hx
    ((c.eventually_nhds (fun y => f y = 0) xs).2 q)
  exact h ((c.eventually_nhds (fun y => f y = 0) hz).1 (mem_of_superset (Metric.ball_mem_nhds _ e0) this))
end ProjectiveVarieties2.OperatorModel.diagonalRestriction2

namespace ProjectiveVarieties2.OperatorModel
open diagonalRestriction2 Classical in
theorem chartDensity_of_laws : ChartAnalysisLaws → holomorphicImpliesAnalytic → FormFactorsThroughPullback := fun C hHyp n Z X ψ Ω hψ h => by
  choose c c' f p hl hf he using h
  have o : IsHolomorphicWithJacobianDensity ψ fun _ => 0 := ⟨hψ, fun z => ⟨_, _, p z, hl z, Eventually.of_forall fun y => by simp⟩⟩
  have D : ∀ z, ∀ᶠ x in 𝓝 z, Datum2 ψ Ω (c z) (c' z) (f z) x := fun z => by
    filter_upwards [ChartTransfer.eventually_pair hψ (p z), ((c z).eventually_nhds _ (p z).2.2.1).1 (hf z), ((c z).eventually_nhds _ (p z).2.2.1).1 (he z)] with x a b e
    refine ⟨a, b, mul_right_cancel₀ (toP_det_ne_zero C a.1 a.2.2.1) ?_⟩
    unfold chartDensity at e
    rw [(c z).left_inv a.2.2.1] at e
    rw [mul_assoc, mul_comm (Ω x), e, mul_assoc, det_chart_change_mul C o a]
    ring
  refine ⟨fun z => if ∀ᶠ x in 𝓝 z, (toMatrix5 (chartDerivAt ψ x)).det = 0 then 0 else f z (c z z) / (toMatrix5 (toP (c' z) (c' z (ψ z)))).det,
    ⟨hψ, fun z => ⟨_, _, p z, hl z, ?_⟩⟩, funext fun z => ?_⟩
  · have m := (p z).2.2.1
    by_cases t : ∀ᶠ x in 𝓝 z, (toMatrix5 (chartDerivAt ψ x)).det = 0
    · refine (ChartTransfer.eventuallyEq_of_chart_eventually (g := fun _ => (0 : ℂ)) m ?_).eventually_nhds.mono fun y e => (differentiableAt_const 0).congr_of_eventuallyEq e
      filter_upwards [t.eventually_nhds, (c z).open_source.mem_nhds m] with x a b
      rw [(c z).left_inv b, if_pos a, mul_zero]
    · refine ((ChartTransfer.eventuallyEq_of_chart_eventually (g := f z) m ?_).eventually_nhds.and (hf z)).mono fun y e => e.2.congr_of_eventuallyEq e.1
      have iff : ∀ x, Pair ψ (c z) (c' z) x → ((∀ᶠ x' in 𝓝 x, (toMatrix5 (chartDerivAt ψ x')).det = 0) ↔
          ∀ᶠ x' in 𝓝 x, (toMatrix5 (fderiv ℝ (chartLocalRep ψ (c z) (c' z)) (c z x'))).det = 0) := fun x a =>
        eventually_congr ((ChartTransfer.eventually_pair hψ a).mono fun x' b => by
          rw [← mul_eq_zero_iff_right (toP_det_ne_zero C b.1 b.2.2.1), det_chart_change_mul C o b, mul_eq_zero_iff_left (toP_det_ne_zero C b.2.1 b.2.2.2)])
      have a : AnalyticAt ℂ (fun y => (toMatrix5 (fderiv ℝ (chartLocalRep ψ (c z) (c' z)) y)).det) (c z z) :=
        hHyp n ℂ _ _ ((Eventually.eventually_nhds (hl z)).mono fun y e => ChartTransfer.regular_of_holomorphic_transition C e)
      filter_upwards [eventually_not_eventually_zero a m fun q => t ((iff z (p z)).2 q), (D z).eventually_nhds] with x b e
      have s := e.self_of_nhds.1
      have u := fun q => b s.2.2.1 ((iff x s).1 q)
      rw [(c z).left_inv s.2.2.1, if_neg u, ChartTransfer.chartLocalRep_apply_chart s.2.2.1]
      exact density_ratio_transfer C hψ e (D x) u
  · obtain ⟨a, -, e⟩ := (D z).self_of_nhds
    have := toP_det_ne_zero C a.2.1 a.2.2.2
    refine mul_left_cancel₀ this (e.trans ?_)
    beta_reduce
    split_ifs with t
    · simp [t.self_of_nhds]
    · field_simp
end ProjectiveVarieties2.OperatorModel
