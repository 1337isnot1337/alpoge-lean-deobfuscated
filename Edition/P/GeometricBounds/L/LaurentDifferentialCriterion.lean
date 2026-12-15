/- Reading edition
Combines box estimates, field arithmetic equation data, and auxiliary duality and growth
hypotheses to prove a criterion relating Laurent-series differential representations to
algebraic function data.
-/

import P.GeometricBounds.D.DifferentialRegularityByPoleOrder
import P.GeometricBounds.R.RationalGrowthAtInfinity
import P.GeometricBounds.F.FiniteNormImpliesTraceDivisibility
import P.GeometricBounds.T.TraceDivisibilityControlsLocalGrowth

open Set Filter Bornology

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials
open LaurentBasics

theorem laurent_differential_criterion : FiniteNormOfDualityAndGrowth := by
  intro _ e hDegree hgr A γ k φ f a D ω hA hk hφ hf hn hr
  obtain ⟨b, hb⟩ := (e.equationData A γ k φ f hA hk hφ hf).1
  have hEqData := eventually_fiber_ncard_eq e.equationData hA hk hφ hf
  obtain ⟨hd, hd'⟩ := hDegree A γ k φ f ω hA hk hφ hf
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl := hr.projector_eq_zero_of_radius_lt hk hφ
    simp [differentialNormSq, forms2]
  obtain ⟨n, ho⟩ : ∃ n : ℕ, a.1.order = -n := ⟨(-a.1.order).toNat, by have := hA.1 a a.2; omega⟩
  obtain ⟨c, hc, R, hR⟩ := hgr A γ k n φ a hA hk hφ ha ho
  have hEventuallyGt : ∀ᶠ T : ℂ in cobounded ℂ, R < ‖T‖ := tendsto_norm_cobounded_atTop.eventually_gt_atTop R
  refine ⟨fun h => ⟨(hr.neg_coeff_eq_zero_iff_degree_bound hk hφ ha ho).2 (lt_of_not_ge fun hle => h.ne ?_),
    hd' a D hr (trace_divisible_of_finite_norm hb hk hEqData hr.1 h)⟩, fun h => norm_sq_lt_top_of_growth_bounds hb
      (local_growth_of_trace_divisibility hb hk hEqData hn hr.1 fun y => ((hd h.2).2 a D y hr).imp fun _ hQ => hQ.2) ?_⟩
  · obtain ⟨c', hc', hl⟩ := scaled_quotient_lower_at_infty hc hr.1 hk hle
    refine norm_sq_eq_top_of_infty_lower_bound hc' ?_
    filter_upwards [hl, hEventuallyGt, hEqData.filter_mono (le_cofinite ℂ)] with T hl hT hcard
    obtain ⟨x, rfl⟩ := nonempty_of_ncard_ne_zero (hcard.trans_ne hk.ne')
    exact ⟨x, rfl, hl _ (hR x hT).1⟩
  · obtain ⟨C, hu⟩ := scaled_quotient_pow_upper_at_infty hc ((hr.neg_coeff_eq_zero_iff_degree_bound hk hφ ha ho).1 h.1)
    refine ⟨k, C, hk, ?_⟩
    filter_upwards [hu, hEventuallyGt] with T hu hT
    rintro x rfl
    exact hu _ (hR x hT).2

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
