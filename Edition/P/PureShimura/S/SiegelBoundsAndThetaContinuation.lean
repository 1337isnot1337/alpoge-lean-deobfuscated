/- Reading edition
Derives Siegel set boundedness from stored bounds and proves analytic continuation of
theta functions near points of a compact set using an extension datum.
-/

import P.PureShimura.P.PeriodDomainChartSpecifications

set_option autoImplicit false
noncomputable section
namespace PureShimura2.N.ThetaExtension
open Matrix Complex Filter Topology PureShimura2.Datum2 Metric

theorem rowSchedule : spanCondition := fun _ a => a.rowSchedule.imp fun _ h _ ⟨t, ht, x, hx, e⟩ => ⟨t, ht, x, hx, e, h t ht x hx _ e⟩

theorem projection_bounds : ThetaAnalyticContinuation := fun D M κ _ θ 𝒯 _ _ B a x₀ h => by
  obtain ⟨Θ, hThetaCont, -, hThetaBound, h0, e⟩ := B.ext a
  obtain ⟨u, v, hu, hvOpen, hSub, hMem, s⟩ := generalized_tube_lemma (isCompact_closedBall (0 : Fin a.m → ℂ) 1)
    (isCompact_singleton (x := D.co D.y₀ x₀)) (isOpen_analyticAt ℂ Θ) fun p m => hThetaCont p ⟨m.1, x₀, h, m.2.symm⟩
  obtain ⟨δ, d0, d⟩ := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).exists_thickening_subset_open hu hSub
  rw [thickening_closedBall d0 zero_le_one] at d
  obtain ⟨δ', hDeltaPos, d'⟩ := Metric.isOpen_iff.1 hvOpen _ (hMem rfl)
  have c : ∀ᶠ η : ℝ in 𝓝 0, Real.exp (Real.pi * η / M) < δ + 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using d0)
  obtain ⟨η, ⟨c1, c2, hEtaBound⟩, hEtaPos⟩ := (((c.and ((gt_mem_nhds hDeltaPos).and (gt_mem_nhds h0))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨η, hEtaPos, Θ, fun p m => s ⟨d (ball_subset_ball c1.le m.1), d' (ball_subset_ball c2.le m.2)⟩,
    (e x₀ h).mono fun x k z y hz => k z y fun j => (neg_lt_neg hEtaBound).trans (hz j)⟩

end PureShimura2.N.ThetaExtension
