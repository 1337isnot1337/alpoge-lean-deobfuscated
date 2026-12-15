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

variable {k : ConstParams} {choiceData : AuxConstants} {P : ParameterSet} {g : AuxiliaryParameters} (h : Choice k choiceData P g)
include h

theorem one_le_C_zero : 1 ≤ P.C₀ := h.scale2.C₀.lo.scaled_adjoint_product_nonneg
theorem scaled_C_zero_add_beta_le_C_zero_aux : 32 * (choiceData.x + 1 + 1) * (P.C₀ + choiceData.β) ≤ P.C₀' := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem cubic_constant_bound_le_n : choiceData.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem Delta_le_v_zero_mul_two_pow_T : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem n_pos : 0 < P.n := h.scale2.n.lo.scaled_adjoint_product_nonneg
theorem n_le_T : P.n ≤ P.T := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem scaled_h_le_C_zero_mul_capacity : 256 * choiceData.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem scaled_C_sq_le_C_zero : 512 * choiceData.C ^ 2 ≤ P.C₀ := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem scaled_C_sq_bound_le_C_zero_aux : 256 * choiceData.C ^ 2 * (choiceData.x + 2) * (P.C₀ + choiceData.β) ≤ P.C₀' := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem constant_sum_mul_n_le_D : (P.C₀ + P.C₀' + choiceData.β) * P.n ≤ P.D := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem triple_T_pow_le_two_pow_l_succ : (P.T + P.T + P.T) ^ choiceData.C₂ ≤ 2 ^ (P.l + 1) := le_of_pow_bounds (h.triple_T_upper_bound.pow _) (.two_pow _) (by rw [h.lin.l]; omega)
theorem scaled_index_count_le_v : (card P.BlockIndex * card (P.FirstSlots k) + (P.π + (P.baseScale2 + (P.firstRadius * 2 + P.layoutScale)))) * 2 ^ (P.l + 1) ≤ P.v := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem three_quarter_pow_mul_l_capacity_le_v : 2 ^ (3 * P.T / 4 + choiceData.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  have := h.sc.sumSmall
  exact le_of_pow_bounds ((Upper.two_pow _).mul (.two_pow _)) h.scale2.v.lo (by simplify_choice_constraints h)
theorem C_two_mul_v_zero_le_v : choiceData.C₂ * P.v₀ ≤ P.v := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem C_two_mul_v_le_two_pow_T : choiceData.C₂ * P.v ≤ 2 ^ P.T := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem triple_T_pow_le_combined_count : (P.T + P.T + P.T) ^ choiceData.C₂ ≤ P.secondVolume k := le_of_pow_bounds (h.triple_T_upper_bound.pow _) combined_count_lower_bound (by rw [h.lin.l]; omega)
theorem ambient_mul_combined_count_le_v : (P.W₀ + P.sizeFactor) * P.secondVolume k ≤ P.v := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem three_quarter_pow_mul_count_le_v : 2 ^ (3 * P.T / 4 + choiceData.C₂) * P.secondVolume k ≤ P.v := by
  have := h.sc.sumSmall
  exact le_of_pow_bounds ((Upper.two_pow _).mul h.combined_count_upper_bound) h.scale2.v.lo (by simplify_choice_constraints h)
theorem encoding_length_le_T : P.levelStepCount ≤ P.T := by simplify_choice_constraints h
theorem encoding_length_sq_le_z_pow : P.levelStepCount ^ 2 ≤ P.z ^ choiceData.e' := le_of_pow_bounds (h.scale2.levelStepCount.up.pow _) (h.scale2.z.lo.pow _) h.sc.τ
theorem C_three_le_z : choiceData.C₃ ≤ P.z := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem log_T_add_two_pow_le_lam : (Nat.log 2 P.T + 2) ^ choiceData.C₃ ≤ P.lam := le_of_pow_bounds (h.log_T_add_two_upper_bound.pow _) h.scale2.lam.lo h.sc.ζ
theorem scaled_n_add_log_sq_le_kt : choiceData.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem W_three_encoding_cost_le_v : P.W₃ * 2 ^ (2 * P.levelStepCount) * (P.levelStepCount + 1) ≤ P.v := by
  have := h.sc.w₃
  exact le_of_pow_bounds ((h.scale2.W₃.up.mul (.two_pow _)).mul (h.scale2.levelStepCount.up.add .one2)) h.scale2.v.lo (by simplify_choice_constraints h)
theorem half_T_encoding_cost_le_v : 2 ^ (P.T / 2 + 2 * P.levelStepCount + P.kt) * P.T ^ choiceData.C₃ ≤ P.v := by
  have := h.sc.sumSmall
  have := h.sc.kt
  exact le_of_pow_bounds ((Upper.two_pow _).mul ((h.triple_T_upper_bound.of_le2 (by omega)).pow _)) h.scale2.v.lo (by simplify_choice_constraints h)
theorem C_three_mul_v_zero_le_v : choiceData.C₃ * P.v₀ ≤ P.v := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem z_sq_mul_lam_mul_v_le_two_pow_T : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem two_le_encoding_length : 2 ≤ P.levelStepCount := by simplify_choice_constraints h

end AuxiliaryTheory.SignedSumProduct.Choice
