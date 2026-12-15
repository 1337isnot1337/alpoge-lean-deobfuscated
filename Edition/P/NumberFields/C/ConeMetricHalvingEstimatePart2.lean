/- Reading edition
Bounds the distance from half of y to z by r − ‖y‖/2 + e²/r when z has norm r and their
distance is at most e ≤ r/2.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.Auxiliary.M.MetricConeInnerProductsAndAddition

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone CompleteCATZeroSpace

theorem cone_halving_distance_bound : ConeHalvingDistanceBound := by
  intro X _ _ _ y z r e hr hd hRadiusCondition he
  have hDistZeroLe : norm2 y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_sq_eq_norm_sq_sub_inner, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_left2, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - norm2 y / 2) * (e ^ 2 / r) := mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - norm2 y), sq_nonneg (e ^ 2 / r)]

end ArithmeticCore.NumberFields.SlopeEstimates
