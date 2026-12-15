/- Reading edition
Derives an exact squared distance identity for a half-scaled point and uses it to bound
the distance error quadratically under a norm lower bound.
-/

import P.Arithmetic.L.LevelInductionApproximationFramework

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory MetricCone

namespace halfScaleEstimate

variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem four_mul_dist_half_sq (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * norm2 x ^ 2 - norm2 y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_left2, hc, pairing2]
  ring

theorem dist_half_le_norm_sub_add_error (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ norm2 x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ norm2 x - norm2 y / 2 + e ^ 2 / c := by
  have h4 := four_mul_dist_half_sq x y
  have hr : norm2 y ≤ norm2 x + dist y x := by
    have := dist_triangle y x 0
    unfold norm2
    linarith
  have hDistNonneg : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have hRatioNonneg : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * norm2 x - norm2 y := by linarith
  have hDistSqLe : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hDistNonneg hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (norm2 x - norm2 y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * norm2 x - norm2 y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA hRatioNonneg]
    nlinarith [sq_nonneg (norm2 x - norm2 y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end halfScaleEstimate

theorem half_scale_distance : halfScaleEstimate := fun x y e c hd hc hx => by
  have := halfScaleEstimate.dist_half_le_norm_sub_add_error x y e c hd hc hx
  linarith

end ArithmeticCore.E.PrimeLifting
