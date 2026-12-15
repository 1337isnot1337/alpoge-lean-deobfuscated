/- Reading edition
Combines analyticity inputs, finite cover sheet properties, polynomial stability balls,
and weight oscillation hypotheses for indexed weights on a finite cover to establish a
bundled pointwise estimate.
-/

import P.GeometricBounds.R.RegularSectionLipschitzBounds
import P.GeometricBounds.B.BoundedOscillationOnSmallBalls
import P.GeometricBounds.P.PointwiseBoundFromBallMass

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

theorem pointwise_weighted_bound_assembly : PointwiseOfCountingAndLocalBounds := by
  intro boundedModels sh heightGapProof hRegular n X _ U ι _ B hU hB
  obtain ⟨a, ha, hSpanEq⟩ := OscillationEstimates.span_bounded_oscillation hRegular hU hB
  refine ⟨a * n, (U.Δ.totalDegree + 1) * (a * n * 2), fun φ hφ f hf => ?_⟩
  obtain ⟨c, hc, M, hM⟩ := hSpanEq φ hφ
  obtain ⟨c₀, hc₀, _, -, hGapBound⟩ := exists_nonvanishing_ball_ratio_bound heightGapProof U.Δ
  obtain ⟨K, hK, hKBound⟩ := distance_ratio_pow_le_const_mul_pow U.Δ ha
  obtain ⟨C, -, hC⟩ := OscillationEstimates.section_value_bound_of_oscillation boundedModels hf M
  have hK₀ : 0 < K := one_pos.trans_le hK
  have hb : 0 < min c (c₀ / K) := lt_min hc (div_pos hc₀ hK₀)
  refine ⟨holomorphic_mul (holomorphic_pow (holomorphic_eval_proj _) _) hf.1, fun x hx => by simp [hf.2.1 x hx],
    C / min c (c₀ / K) ^ (2 * n), fun x hx => ?_⟩
  have hρ := (distance_ratio_pos_iff U.Δ (U.p x)).2 (hU.2.1 x hx)
  have hr : 0 < min c (c₀ / K) * normalizedEvalNorm U.Δ (U.p x) ^ a := mul_pos hb (pow_pos hρ a)
  have hle : min c (c₀ / K) * normalizedEvalNorm U.Δ (U.p x) ^ a ≤ c₀ * normalizedEvalNorm U.Δ (U.p x) :=
    calc _ ≤ c₀ / K * (K * normalizedEvalNorm U.Δ (U.p x) ^ 1) :=
          mul_le_mul (min_le_right _ _) (hKBound _) (pow_pos hρ a).le (div_pos hc₀ hK₀).le
      _ = _ := by field_simp
  obtain ⟨σ, hσ, e⟩ := exists_section_through_point_convex sh hU isOpen_ball (convex_ball _ _)
    (fun ζ hζ => (hGapBound _ ζ (ball_subset_ball hle hζ)).1) hx (mem_ball_self hr)
  have h := hC _ _ σ hr hσ fun ζ hζ => by
    have := hM _ _ σ hσ (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos hρ a).le) ζ hζ
    linarith [(abs_le.1 this).2]
  rw [e] at h
  have hw := pow_pos (one_add_sum_norm_sq_pos (U.p x)) ((U.Δ.totalDegree + 1) * (a * n * 2))
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add, exp_nat_mul_weight, norm_mul, norm_pow,
    norm_eval_eq_distance_ratio_mul, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb _), ← mul_assoc]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h hw.le)
  generalize 1 + normSq2 (U.p x) = w
  ring

end ArithmeticCore.MilnorWood2.ChartCover2
