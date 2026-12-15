/- Reading edition
Proves that if two analytic functions on a preconnected covered set have identically zero
product, then one of them vanishes everywhere on that set.
-/

import P.PureShimura.A.AnalyticActionAlgebraicCoverFramework
set_option autoImplicit false

namespace PureShimura2.FunctionalTranscendence
open Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization

open Filter Topology

theorem analytic_zero_divisor_dichotomy : ZeroProductFromIdentityPrinciple := by
  intro hC g d e _ _ h S Γ hS hpre F F' hF
  rcases S.eq_empty_or_nonempty with hE | ⟨p0, hp0⟩
  · left
    intro p hp
    simp [hE] at hp
  obtain ⟨r, hr, 𝓑, -, hBasis, hcov⟩ := hS.loc p0.1 (hS.mem p0 hp0).1
  have hw0 : p0.1 ∈ Metric.ball p0.1 r := Metric.mem_ball_self hr
  obtain ⟨-, -, σ, hSigma, -⟩ := hcov p0 hp0 hw0
  obtain ⟨pt, hmem⟩ := hBasis σ hSigma
  have hBallOpen : IsOpen (Metric.ball p0.1 r) := Metric.isOpen_ball
  have hcomp : ∀ G : ParameterFiberPair g d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ G p) →
      AnalyticOnNhd ℂ (fun w => G (w, σ w)) (Metric.ball p0.1 r) := fun G hG w hw =>
    AnalyticAt.comp (f := fun x => (x, σ x)) (hG _ (hmem w hw)) (analyticAt_id.prod (pt w hw))
  have hAnalyticAll : ∀ G : ParameterFiberPair g d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ G p) →
      (∀ w ∈ Metric.ball p0.1 r, G (w, σ w) = 0) → ∀ p ∈ S, G p = 0 := by
    intro G hG h0
    refine hC g d e h S Γ hS hpre G (fun p hp => (hG p hp).restrictScalars)
      ⟨p0.1, σ, (pt _ hw0).continuousAt, ?_⟩
    filter_upwards [hBallOpen.mem_nhds hw0] with w hw
    exact ⟨hmem w hw, h0 w hw⟩
  by_cases h1 : ∀ w ∈ Metric.ball p0.1 r, F (w, σ w) = 0
  · exact Or.inl (hAnalyticAll F (fun p hp => (hF p hp).1) h1)
  · right
    push Not at h1
    obtain ⟨basePoint, hw1, hZero⟩ := h1
    have hEventuallyZero : (fun w => F' (w, σ w)) =ᶠ[𝓝 basePoint] 0 := by
      filter_upwards [(hcomp F (fun p hp => (hF p hp).1) basePoint hw1).continuousAt.eventually_ne hZero,
        hBallOpen.mem_nhds hw1] with w hw hwB
      exact (mul_eq_zero.1 (hF _ (hmem w hwB)).2.2).resolve_left hw
    exact hAnalyticAll F' (fun p hp => (hF p hp).2.1) fun w hw =>
      (hcomp F' fun p hp => (hF p hp).2.1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hw1 hEventuallyZero hw

end PureShimura2.FunctionalTranscendence
