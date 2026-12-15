/- Reading edition
Combines the product and local maximum rules for analytic supports with a radial disk
weight to derive an explicit pointwise upper bound.
-/

import P.Hypersurfaces.H.HypersurfaceMetricProofFramework

open Filter Topology Metric

namespace SmoothHypersurfaces2.OperatorModel

theorem schwarz_disk_bound_of_support_rules : AnalyticSupportRules → SchwarzDiskBound := by
  intro ⟨s1, s2, hSumEstimate3⟩ Ψ t₀ R c c0 co pathValue t m
  rw [mem_ball_iff_norm] at m
  have a0 := norm_nonneg (t - t₀)
  have sq : ∀ {a b : ℝ}, 0 ≤ a → a < b → 0 < (b ^ 2 - a ^ 2) ^ 2 := fun h l => pow_pos (sub_pos.2 (pow_lt_pow_left₀ l h two_ne_zero)) 2
  rw [le_div_iff₀ (sq a0 m)]
  rcases le_or_gt (Ψ t) 0 with z | z
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos c0.le z) (sq_nonneg _)).trans (by positivity)
  have height_bound_of_offdiag : Continuous fun ρ : ℝ => c * Ψ t * (ρ ^ 2 - ‖t - t₀‖ ^ 2) ^ 2 := by fun_prop
  refine le_of_tendsto ((height_bound_of_offdiag.tendsto R).mono_left (nhdsWithin_le_nhds (s := Set.Iio R))) (mem_of_superset (Ioo_mem_nhdsLT m) fun ρ ⟨l, u⟩ => ?_)
  have netParams : Continuous fun s : ℂ => (ρ ^ 2 - ‖s - t₀‖ ^ 2) ^ 2 := by fun_prop
  have tm : t ∈ closedBall t₀ ρ := mem_closedBall_iff_norm.2 l.le
  obtain ⟨s, scaleChain, hMax2⟩ := (isCompact_closedBall t₀ ρ).exists_isMaxOn (f := fun s => Ψ s * (ρ ^ 2 - ‖s - t₀‖ ^ 2) ^ 2) ⟨t, tm⟩
    ((co.mono (closedBall_subset_ball u)).mul netParams.continuousOn)
  have le : Ψ t * (ρ ^ 2 - ‖t - t₀‖ ^ 2) ^ 2 ≤ Ψ s * (ρ ^ 2 - ‖s - t₀‖ ^ 2) ^ 2 := hMax2 tm
  have hOrderAux := (mul_pos z (sq a0 l)).trans_le le
  have lt : ‖s - t₀‖ < ρ := (mem_closedBall_iff_norm.1 scaleChain).lt_of_ne fun e => by
    rw [e, sub_self, zero_pow two_ne_zero, mul_zero] at hOrderAux
    exact hOrderAux.false
  have w := sq (norm_nonneg _) lt
  have k := s2 _ s _ (s1 _ _ s _ _ (pathValue s (closedBall_subset_ball u scaleChain) ((mul_pos_iff_of_pos_right w).1 hOrderAux)) (hSumEstimate3 t₀ s ρ lt))
    (hMax2.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball_iff_norm.2 lt)))
  have k' := (le_div_iff₀ w).1 (sub_nonpos.1 ((sub_eq_add_neg _ _).trans_le k))
  have r2 : ρ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (a0.trans l.le) u.le 2
  have := mul_le_mul_of_nonneg_left le c0.le
  change c * Ψ t * (ρ ^ 2 - ‖t - t₀‖ ^ 2) ^ 2 ≤ 2 * R ^ 2
  linarith

end SmoothHypersurfaces2.OperatorModel
