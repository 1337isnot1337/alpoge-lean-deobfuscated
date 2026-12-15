/- Reading edition
Proves an exterior maximum principle on the complement of the open unit disc for functions
vanishing at infinity with locally constant positive local maxima, together with the
power-root inequality trick.
-/

import P.GeometricBounds.A.AnalyticAndAlgebraicEstimateDependencies

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace WeightAnalysis

theorem le_of_exterior_local_max_const {v : ℂ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hc : ContinuousOn v {s | 1 ≤ ‖s‖})
    (hlim : Tendsto v (Bornology.cobounded ℂ) (𝓝 0))
    (hLocalConst : ∀ s, 1 < ‖s‖ → 0 < v s → IsLocalMax v s → ∀ᶠ z in 𝓝 s, v z = v s)
    (hCircle : ∀ s, ‖s‖ = 1 → v s ≤ b) {s : ℂ} (hs : 1 ≤ ‖s‖) : v s ≤ b := by
  by_contra hlt
  have hbs : b < v s := not_le.mp hlt
  have hpos : 0 < v s := hb.trans_lt hbs
  have hClosedNorm : IsClosed {z : ℂ | 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have hK : IsCompact ({z : ℂ | 1 ≤ ‖z‖} ∩ v ⁻¹' Ici (v s)) := by
    refine Metric.isCompact_of_isClosed_isBounded (hc.preimage_isClosed_of_isClosed hClosedNorm isClosed_Ici) ?_
    refine Bornology.IsBounded.subset ?_ inter_subset_right
    rw [Bornology.isBounded_def]
    filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with z hz
    exact not_le.mpr hz
  obtain ⟨y, hy, hyMax⟩ := hK.exists_isMaxOn ⟨s, hs, le_refl (v s)⟩ (hc.mono inter_subset_left)
  have hVLe : ∀ z : ℂ, 1 ≤ ‖z‖ → v z ≤ v y := fun z hz => by
    by_cases h : v s ≤ v z
    · exact hyMax ⟨hz, h⟩
    · exact (not_le.mp h).le.trans hy.2
  have hK' : IsCompact ({z : ℂ | 1 ≤ ‖z‖} ∩ v ⁻¹' Ici (v y)) :=
    hK.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hClosedNorm isClosed_Ici)
      fun z hz => ⟨hz.1, le_trans (b := v y) hy.2 hz.2⟩
  obtain ⟨w, hw, hwMax⟩ := hK'.exists_isMaxOn ⟨y, hy.1, le_refl (v y)⟩ continuous_norm.continuousOn
  have hVsLe : v s ≤ v w := le_trans hy.2 hw.2
  have hw1 : 1 < ‖w‖ := lt_of_le_of_ne hw.1 fun h => absurd (hCircle w h.symm) (not_le.mpr (hbs.trans_le hVsLe))
  have hNormGt : ∀ᶠ z in 𝓝 w, 1 < ‖z‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hw1
  have hloc : IsLocalMax v w := hNormGt.mono fun z hz => (hVLe z hz.le).trans hw.2
  have hnorm : IsLocalMax (fun z : ℂ => ‖z‖) w := by
    filter_upwards [hNormGt, hLocalConst w hw1 (hpos.trans_le hVsLe) hloc] with z hz hz'
    exact hwMax ⟨hz.le, show v y ≤ v z from hz' ▸ hw.2⟩
  have hTendsto : Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝[>] 1) (𝓝 w) := by
    have : Continuous fun t : ℝ => (t : ℂ) * w := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, htNorm⟩ := ((hTendsto.eventually hnorm).and self_mem_nhdsWithin).exists
  beta_reduce at ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at ht
  nlinarith

theorem le_of_pow_le_mul_pow {u b K : ℝ} (hb : 0 ≤ b) (h : ∀ k : ℕ, u ^ k ≤ K * b ^ k) : u ≤ b := by
  by_contra hlt
  have hbu : b < u := not_le.mp hlt
  rcases hb.eq_or_lt with rfl | hb'
  · have := h 1
    simp at this
    linarith
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt K ((one_lt_div hb').mpr hbu)
    rw [div_pow, lt_div_iff₀ (pow_pos hb' k)] at hk
    exact absurd (h k) (not_le.mpr hk)

end WeightAnalysis

end ArithmeticCore.MilnorWood2.ChartCover2
