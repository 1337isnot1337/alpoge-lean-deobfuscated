/- Reading edition
Combines finite cover sheet properties, root finiteness, and the ramification-index sum
identity over each cusp to establish a two-part bundled property for one-dimensional
covers equipped with cusp charts.
-/

import P.GeometricBounds.G.GlobalBoundsFromLocalLogarithmicModels
import P.GeometricBounds.L.LogarithmicGrowthOfFiberSums

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

open FiberLogarithmicEstimates CurveData3 in
theorem curve_cusp_chart_facts_assembly : CuspGrowthAndDegreeFromChartFacts := by
  intro sh X _ C k β e σ r hC h
  refine ⟨fun φ a hφ ha => ?_, fun b hb => sum_cusp_exponents_eq_degree sh hC h hb⟩
  have hFinite := finite_univariate_zero_set hC.1
  have hβ : ∀ i b, β i = some b → b ∈ hFinite.toFinset := fun i b hb => hFinite.mem_toFinset.2 ((h.2.2.1 i).2.1 b hb)
  let A : ℂ →₀ ℝ := Finsupp.onFinset hFinite.toFinset (fun b => ∑ i with β i = some b, a i) fun b hb =>
    let ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    hβ i b (Finset.mem_filter.1 hi).2
  have hs : -∑ i, a i + (A.sum fun _ r => r) = -∑ i with β i = none, a i := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.insertNone hFinite.toFinset) (g := β)
      (fun i _ => Finset.mem_insertNone.2 (hβ i)) a
    rw [Finset.sum_insertNone] at h1
    rw [Finsupp.onFinset_sum _ fun _ => rfl, ← h1]
    ring
  obtain ⟨c, hc⟩ := bounded_sub_log_model A (-∑ i, a i) hFinite
    (fun b hb => hFinite.mem_toFinset.1 (Finsupp.support_onFinset_subset hb))
    (F := fun z => ∑ᶠ x ∈ C.stableLead (fun _ => z), φ x)
    (fun K hK hd => fiber_sum_bounded_on_compact sh hC hK (fun z hz h0 => disjoint_left.1 hd hz h0) hφ)
    (fun b hb => by
      simpa only [puiseuxCoord, pow_one, Option.elim_some, A, Finsupp.onFinset_apply] using
        fiber_sum_log_growth_at_cusp h ha (b := some b) fun c hc => Option.some.inj hc ▸ hb)
    (by
      simpa only [puiseuxCoord, pow_one, Option.elim_none, hs, neg_mul, ← sub_eq_add_neg] using
        fiber_sum_log_growth_at_cusp h ha (b := none) fun c hc => nomatch hc)
  refine ⟨A, c, fun s hs _ => ?_⟩
  have h1 := hc (s 0) fun h0 => hs (const_apply_zero_eq s ▸ h0)
  rwa [const_apply_zero_eq, ← sum_norm_sq_fin_one] at h1

end ArithmeticCore.MilnorWood2.ChartCover2
