/- Reading edition
Bounds squared norms on radius-two balls, derives a weighted local Lipschitz estimate for
complex multivariate polynomials on unit balls, and combines it with a growth bound to
construct a polynomial stability ball.
-/

import P.GeometricBounds.C.ComplexCoordinateAndPolynomialGrowthBounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace PolynomialStabilityBall

private theorem one_add_norm_sq_le_on_ball_two {n : ℕ} {ξ w : ComplexVec n} (hw : w ∈ ball ξ 2) :
    1 + normSq2 w ≤ (8 * n + 2) * (1 + normSq2 ξ) := by
  have h1 := sum_norm_sq_add_le ξ (w - ξ)
  have h2 := sum_norm_sq_le_card_mul_norm_sq3 (w - ξ)
  have h3 : ‖w - ξ‖ ^ 2 ≤ 2 ^ 2 := by
    gcongr
    exact (mem_ball_iff_norm.1 hw).le
  rw [add_sub_cancel] at h1
  rw [Fintype.card_fin] at h2
  have h4 : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [sum_norm_sq_nonneg19 ξ, mul_nonneg h4 (sum_norm_sq_nonneg19 ξ), mul_le_mul_of_nonneg_left h3 h4]

theorem mv_polynomial_local_lipschitz {n : ℕ} (Δ : MvPolynomial (Fin n) ℂ) : ∃ K > (0 : ℝ), ∀ ξ ζ : ComplexVec n, ‖ζ - ξ‖ ≤ 1 →
    ‖MvPolynomial.eval ζ Δ - MvPolynomial.eval ξ Δ‖ ≤ K * (1 + normSq2 ξ) ^ Δ.totalDegree * ‖ζ - ξ‖ := by
  obtain ⟨C, hC, hb⟩ := exists_pos_norm_eval_le Δ
  refine ⟨C * (8 * n + 2) ^ Δ.totalDegree, by positivity, fun ξ ζ hζ => ?_⟩
  have key : ∀ w ∈ ball ξ 2,
      ‖MvPolynomial.eval w Δ‖ ≤ C * (8 * n + 2) ^ Δ.totalDegree * (1 + normSq2 ξ) ^ Δ.totalDegree := by
    intro w hw
    rw [mul_assoc, ← mul_pow]
    refine (hb w).trans ?_
    have h0 := one_add_sum_norm_sq_pos w
    gcongr
    exact one_add_norm_sq_le_on_ball_two hw
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (c := ξ) (z := ζ) (R₁ := 2)
    (R₂ := 2 * (C * (8 * n + 2) ^ Δ.totalDegree * (1 + normSq2 ξ) ^ Δ.totalDegree))
    (differentiable_mv_polynomial_eval2 Δ).differentiableOn (fun w hw => by
      rw [mem_closedBall_iff_norm]
      linarith [norm_sub_le (MvPolynomial.eval w Δ) (MvPolynomial.eval ξ Δ), key w hw,
        key ξ (mem_ball_self two_pos)]) (mem_ball_iff_norm.2 (by linarith))
  simpa [dist_eq_norm] using h

end PolynomialStabilityBall

theorem mv_polynomial_stability_ball : PolynomialLocalVariationBound := by
  intro n Δ
  obtain ⟨C, hC, hb⟩ := exists_pos_norm_eval_le Δ
  obtain ⟨K, hK, hL⟩ := PolynomialStabilityBall.mv_polynomial_local_lipschitz Δ
  refine ⟨min C⁻¹ (2 * K)⁻¹, by positivity, fun ξ => ?_⟩
  have hN : 0 < (1 + normSq2 ξ) ^ Δ.totalDegree := pow_pos (one_add_sum_norm_sq_pos ξ) _
  have h1 : min C⁻¹ (2 * K)⁻¹ * ‖MvPolynomial.eval ξ Δ‖ ≤ (1 + normSq2 ξ) ^ Δ.totalDegree :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans ((inv_mul_le_iff₀ hC).2 (hb ξ))
  refine ⟨h1, fun ζ hζ => ?_⟩
  rw [mem_closedBall_iff_norm] at hζ
  have h2 := hL ξ ζ (hζ.trans ((div_le_one hN).2 h1))
  have h3 := ((le_div_iff₀ hN).1 hζ).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  rw [le_inv_mul_iff₀ (by positivity)] at h3
  linarith

end ArithmeticCore.MilnorWood2.ChartCover2
