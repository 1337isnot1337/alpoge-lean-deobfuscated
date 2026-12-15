/- Reading edition
Establishes lower and upper bounds for the forward construction parameters, including
polynomial and exponential capacity estimates involving T, v and the encoding length.
-/

module

public import P.Auxiliary.D.DerivedChoiceParameterGrowthBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Choice
open Log2 FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)

variable {k : ConstParams} {hFirstTerm : AuxConstants} {P : ParameterSet} {g : AuxiliaryParameters} (h : Choice k hFirstTerm P g)
include h

theorem one_le_C_zero : 1 ≤ P.C₀ := h.scale2.C₀.lo.scaled_adjoint_product_nonneg
theorem scaled_C_zero_add_beta_le_C_zero_aux : 32 * (hFirstTerm.x + 1 + 1) * (P.C₀ + hFirstTerm.β) ≤ P.C₀' := by
  unpackBounds h
  proveSizeBound h
theorem cubic_constant_bound_le_n : hFirstTerm.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  unpackBounds h
  proveSizeBound h
theorem Delta_le_v_zero_mul_two_pow_T : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  unpackBounds h
  proveSizeBound h
theorem n_pos : 0 < P.n := h.scale2.n.lo.scaled_adjoint_product_nonneg
theorem n_le_T : P.n ≤ P.T := by
  unpackBounds h
  proveSizeBound h
theorem scaled_h_le_C_zero_mul_capacity : 256 * hFirstTerm.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  unpackBounds h
  proveSizeBound h
theorem scaled_C_sq_le_C_zero : 512 * hFirstTerm.C ^ 2 ≤ P.C₀ := by
  unpackBounds h
  proveSizeBound h
theorem scaled_C_sq_bound_le_C_zero_aux : 256 * hFirstTerm.C ^ 2 * (hFirstTerm.x + 2) * (P.C₀ + hFirstTerm.β) ≤ P.C₀' := by
  unpackBounds h
  proveSizeBound h
theorem constant_sum_mul_n_le_D : (P.C₀ + P.C₀' + hFirstTerm.β) * P.n ≤ P.D := by
  unpackBounds h
  proveSizeBound h
theorem triple_T_pow_le_two_pow_l_succ : (P.T + P.T + P.T) ^ hFirstTerm.C₂ ≤ 2 ^ (P.l + 1) := le_of_upper_bound (h.triple_T_upper_bound.pow _) (.two_pow _) (by rw [h.lin.l]; omega)
theorem scaled_index_count_le_v : (card P.BlockIndex * card (P.FirstSlots k) + (P.π + (P.inWidth + (P.firstRadius * 2 + P.auxWidth)))) * 2 ^ (P.l + 1) ≤ P.v := by
  unpackBounds h
  proveSizeBound h
theorem three_quarter_pow_mul_l_capacity_le_v : 2 ^ (3 * P.T / 4 + hFirstTerm.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  have := h.sc.paramBound
  exact le_of_upper_bound ((Upper.two_pow _).mul (.two_pow _)) h.scale2.v.lo (by orthogonal_point_hyp h)
theorem C_two_mul_v_zero_le_v : hFirstTerm.C₂ * P.v₀ ≤ P.v := by
  unpackBounds h
  proveSizeBound h
theorem C_two_mul_v_le_two_pow_T : hFirstTerm.C₂ * P.v ≤ 2 ^ P.T := by
  unpackBounds h
  proveSizeBound h
theorem triple_T_pow_le_combined_count : (P.T + P.T + P.T) ^ hFirstTerm.C₂ ≤ P.secondVolume k := le_of_upper_bound (h.triple_T_upper_bound.pow _) combined_count_lower_bound (by rw [h.lin.l]; omega)
theorem ambient_mul_combined_count_le_v : (P.W₀ + P.ambient) * P.secondVolume k ≤ P.v := by
  unpackBounds h
  proveSizeBound h
theorem three_quarter_pow_mul_count_le_v : 2 ^ (3 * P.T / 4 + hFirstTerm.C₂) * P.secondVolume k ≤ P.v := by
  have := h.sc.paramBound
  exact le_of_upper_bound ((Upper.two_pow _).mul h.combined_count_upper_bound) h.scale2.v.lo (by orthogonal_point_hyp h)
theorem encoding_length_le_T : P.levelStepCount ≤ P.T := by orthogonal_point_hyp h
theorem encoding_length_sq_le_z_pow : P.levelStepCount ^ 2 ≤ P.z ^ hFirstTerm.e' := le_of_upper_bound (h.scale2.levelStepCount.up.pow _) (h.scale2.z.lo.pow _) h.sc.τ
theorem C_three_le_z : hFirstTerm.C₃ ≤ P.z := by
  unpackBounds h
  proveSizeBound h
theorem log_T_add_two_pow_le_lam : (Nat.log 2 P.T + 2) ^ hFirstTerm.C₃ ≤ P.lam := le_of_upper_bound (h.log_T_add_two_upper_bound.pow _) h.scale2.lam.lo h.sc.ζ
theorem scaled_n_add_log_sq_le_kt : hFirstTerm.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  unpackBounds h
  proveSizeBound h
theorem W_three_encoding_cost_le_v : P.W₃ * 2 ^ (2 * P.levelStepCount) * (P.levelStepCount + 1) ≤ P.v := by
  have := h.sc.w₃
  exact le_of_upper_bound ((h.scale2.W₃.up.mul (.two_pow _)).mul (h.scale2.levelStepCount.up.add .one2)) h.scale2.v.lo (by orthogonal_point_hyp h)
theorem half_T_encoding_cost_le_v : 2 ^ (P.T / 2 + 2 * P.levelStepCount + P.kt) * P.T ^ hFirstTerm.C₃ ≤ P.v := by
  have := h.sc.paramBound
  have := h.sc.kt
  exact le_of_upper_bound ((Upper.two_pow _).mul ((h.triple_T_upper_bound.of_le2 (by omega)).pow _)) h.scale2.v.lo (by orthogonal_point_hyp h)
theorem C_three_mul_v_zero_le_v : hFirstTerm.C₃ * P.v₀ ≤ P.v := by
  unpackBounds h
  proveSizeBound h
theorem z_sq_mul_lam_mul_v_le_two_pow_T : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  unpackBounds h
  proveSizeBound h
theorem two_le_encoding_length : 2 ≤ P.levelStepCount := by orthogonal_point_hyp h

end AuxiliaryTheory.SignedSumProduct.Choice
