/- Reading edition
Proves that if a·log(1/(s−1)) is eventually at most b·log(1/(s−1)) plus a constant as s
approaches 1 from above, then a ≤ b.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

theorem le_of_log_pole_comparison (a b C : ℝ)
    (h : ∀ᶠ s : ℝ in 𝓝[>] 1, a * Real.log (1 / (s - 1)) ≤ b * Real.log (1 / (s - 1)) + C) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  have h1 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_id.sub continuous_const).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using (show (1:ℝ) < s from hs)
  have h2 : Tendsto (fun s : ℝ => 1 / (s - 1)) (𝓝[>] 1) atTop := by
    have := tendsto_inv_nhdsGT_zero.comp h1
    simp only [one_div]
    exact this
  have h3 : Tendsto (fun s : ℝ => (a - b) * Real.log (1 / (s - 1))) (𝓝[>] 1) atTop :=
    (Real.tendsto_log_atTop.comp h2).const_mul_atTop (sub_pos.mpr hlt)
  obtain ⟨s, hs1, hsGtC⟩ := (h.and (h3.eventually_gt_atTop C)).exists
  nlinarith

end ResidueRing

end RayNormReciprocity

end Deduction2
