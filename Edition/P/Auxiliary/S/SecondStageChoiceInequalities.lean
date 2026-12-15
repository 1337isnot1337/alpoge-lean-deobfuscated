/- Reading edition
Verifies second-stage divisibility and admissibility conditions together with bounds on
class counts, scaled multiplicities, encoding lengths and the combined construction cost.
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

theorem one_le_I_two : 1 ≤ P.I₂ := by simplify_choice_constraints h
theorem alpha_add_three_le_two_pow_I_two : P.α k + 3 ≤ 2 ^ P.I₂ := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem one_le_second_constant : 1 ≤ P.RoutingDataIndex := h.scale2.RoutingDataIndex.lo.scaled_adjoint_product_nonneg
theorem scaled_second_constant_le_aux : k.K * P.RoutingDataIndex ≤ P.thirdScaleBound := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem second_cubic_bound_le_block_size : k.n₀ * (P.RoutingDataIndex + P.thirdScaleBound) ^ 3 ≤ P.secondaryScale := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem second_block_size_dvd_two_pow_l_two : P.secondaryScale ∣ 2 ^ P.l₂ := by
  rw [h.scale2.secondaryScale]
  exact pow_dvd_pow _ (by simplify_choice_constraints h)
theorem scaled_block_size_le_two_pow_l_two : k.K * P.secondaryScale ≤ 2 ^ P.l₂ := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem second_scaled_block_le_D_one : k.K * (P.RoutingDataIndex + P.thirdScaleBound) * P.secondaryScale ≤ P.D₁ := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem one_le_gamma_two : 1 ≤ P.γ₂ := h.scale2.γ₂.lo.scaled_adjoint_product_nonneg
theorem gamma_two_le_two_pow_I_two : P.γ₂ ≤ 2 ^ P.I₂ := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem second_offset_lt_two_pow_second_width : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.alphaBound := by
  rw [h.lin.alphaBound]
  extract_choice_bounds h
  prove_choice_size_bound h
theorem one_le_y_two : 1 ≤ P.y₂ k := h.y_two_lower_bound.scaled_adjoint_product_nonneg
theorem combined_index_card_le_y_two : card (P.FirstLayer k) ≤ P.y₂ k := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem scaled_y_two_le_two_pow_T_two : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂ := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem scaled_sigma_three_le_n_two : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem second_scale_cost_le_second_height : P.c₂ + P.W₀ * 2 ^ P.T * P.secondScale k * (4 * (k.K * 2 ^ P.l₂ * size2 (2 ^ P.l₂)) + 3) + P.s ≤ P.secondScaleBound := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem second_admissible_scale : (gadgetParams k.K P.RoutingDataIndex P.thirdScaleBound P.l₂).AdmissibleScale P.secondScaleBound (P.W₀ * 2 ^ P.T * P.secondScale k) P.σ₂ := by
  have : Lower (P.RoutingDataIndex * 2 ^ P.l₂ / k.K) (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ + P.l₂ - g.ν) :=
    (h.scale2.RoutingDataIndex.lo.mul (.two_pow _)).isBetweenAt_of_affine h.small_parameters.K h.K (by simplify_choice_constraints h)
  have : Lower (P.thirdScaleBound * 2 ^ P.l₂ / k.K) (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ + P.l₂ - g.ν) :=
    (h.scale2.thirdScaleBound.lo.mul (.two_pow _)).isBetweenAt_of_affine h.small_parameters.K h.K (by simplify_choice_constraints h)
  simp only [GadgetParams.AdmissibleScale, gadgetParams]
  extract_choice_bounds h
  constructor <;> prove_choice_size_bound h
theorem second_combined_count_bound :
    2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.FirstLayer k) * 2 ^ P.T₂)) ≤ P.localScale * (2 ^ (k.a * P.I₂ + 1) * P.γ₂) := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem second_scaled_n_two_bound : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.firstScaleBound * 2 ^ (k.a * P.I₂ + 1) := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem class_counts_le_two_pow_Lambda : ∀ b, 2 * (P.sideBound b * (2 ^ (k.a * P.I₂ + 1) + card (P.SecondLayer k)) + P.firstLayerVolume k + 1) ≤ 2 ^ P.Λ := by
  extract_choice_bounds h
  rintro (_ | _) <;> simp only [ParameterSet.sideBound, Bool.cond_false, Bool.cond_true] <;> prove_choice_size_bound h
theorem scaled_n_two_lt_two_pow_Lambda : P.secondScale k < 2 ^ P.Λ := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem q_two_le_two_pow_Lambda : P.q₂ k ≤ 2 ^ P.Λ := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem scaled_sigma_two_le_sigma_three_mul : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.sizeFactor * 2 ^ P.T) := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem ambient_cost_le_x_two : (P.W₀ + P.sizeFactor + 1) * P.T ^ 5 ≤ P.x₂ := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem x_two_le_two_pow_T : P.x₂ ≤ 2 ^ P.T := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem W_zero_mul_scaled_n_two_le_two_pow_T : P.W₀ * P.secondScale k ≤ 2 ^ P.T := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem c_add_scaled_cost_le_c_two : P.c + P.firstCost k * 2 ^ P.T ≤ P.c₂ := by
  extract_choice_bounds h
  prove_choice_size_bound h

theorem dist2 : P.D₁ * P.secondGadgetSize k + P.secondGadgetSize k < 2 ^ P.d := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem two_pow_d_le_D : 2 ^ P.d ≤ P.D := h.scale2.D.lo
theorem second_encoding_length_bound : card (P.SecondLayer k) + (P.totalDepth k + 1) * (P.d + 1) + 3 ≤ P.levelStepCount := by
  have := h.last_stage_index_upper_bound
  extract_choice_bounds h
  prove_choice_size_bound h
theorem twice_combined_width_bound : 2 * P.blockCost ≤ P.W₃ * 2 ^ (2 * P.levelStepCount) := by
  have := h.sc.w₃
  exact le_of_pow_bounds (Upper.eq_zero_of_zsmul_eq_zero.mul h.combined_width_upper_bound) (h.scale2.W₃.lo.mul (.two_pow _)) (by simplify_choice_constraints h)
theorem combined_cost_le_second_height : P.c + (P.firstCost k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.blockCost * P.levelStepCount + 1) * 2 ^ P.T + P.s ≤ P.secondScaleBound := by
  have := h.p_two_capital_S_upper_bound
  extract_choice_bounds h
  prove_choice_size_bound h

end AuxiliaryTheory.SignedSumProduct.Choice
