/- Reading edition
Records the numerical inequalities satisfied by second-stage parameter choices, covering
index widths, gadget sizes, scale admissibility, budget bounds, and depth constraints
relative to powers of two.
-/

module
public import P.Auxiliary.D.DerivedParameterUpperBoundsPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Choice
open Log2 FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)

variable {k : ConstParams} {choiceData : AuxConstants} {P : ParameterSet} {g : AuxiliaryParameters} (h : Choice k choiceData P g)
include h

theorem one_le_I_two : 1 ≤ P.I₂ := by
  simplify_choice_constraints h
theorem alpha_add_three_le_two_pow_I_two : P.α k + 3 ≤ 2 ^ P.I₂ := by
  collect_choice_parameters h; prove_choice_size_bound h
theorem one_le_second_constant : 1 ≤ P.RoutingDataIndex := by
  exact (Choice.scale2 h).RoutingDataIndex.lo.scaled_adjoint_product_nonneg
theorem scaled_second_constant_le_aux : k.K * P.RoutingDataIndex ≤ P.thirdScaleBound := by
  collect_choice_parameters h; prove_choice_size_bound h
theorem second_cubic_bound_le_block_size : k.n₀ * (P.RoutingDataIndex + P.thirdScaleBound) ^ 3 ≤ P.secondaryScale := by
  collect_choice_parameters h; prove_choice_size_bound h
theorem second_block_size_dvd_two_pow_l_two : P.secondaryScale ∣ 2 ^ P.l₂ := by
  rw [(Choice.scale2 h).secondaryScale]; exact Nat.pow_dvd_pow 2 (by simplify_choice_constraints h)
theorem scaled_block_size_le_two_pow_l_two : k.K * P.secondaryScale ≤ 2 ^ P.l₂ := by
  collect_choice_parameters h; prove_choice_size_bound h
theorem second_scaled_block_le_D_one : k.K * (P.RoutingDataIndex + P.thirdScaleBound) * P.secondaryScale ≤ P.D₁ := by
  collect_choice_parameters h; prove_choice_size_bound h
theorem one_le_gamma_two : 1 ≤ P.γ₂ := by
  exact (Choice.scale2 h).γ₂.lo.scaled_adjoint_product_nonneg
theorem gamma_two_le_two_pow_I_two : P.γ₂ ≤ 2 ^ P.I₂ := by
  exact (Choice.scale2 h).γ₂.up
theorem second_offset_lt_two_pow_second_width : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.alphaBound := by
  rw [(Choice.lin h).alphaBound]; collect_choice_parameters h; prove_choice_size_bound h
theorem one_le_y_two : 1 ≤ P.y₂ k := by
  exact (Choice.y_two_lower_bound h).scaled_adjoint_product_nonneg
theorem combined_index_card_le_y_two : card (P.FirstLayer k) ≤ P.y₂ k := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem scaled_y_two_le_two_pow_T_two : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂ := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem scaled_sigma_three_le_n_two : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem second_scale_cost_le_second_height : P.c₂ + P.W₀ * 2 ^ P.T * P.secondScale k * (4 * (k.K * 2 ^ P.l₂ * size2 (2 ^ P.l₂)) + 3) + P.s ≤ P.secondScaleBound := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem second_admissible_scale : (gadgetParams k.K P.RoutingDataIndex P.thirdScaleBound P.l₂).AdmissibleScale P.secondScaleBound (P.W₀ * 2 ^ P.T * P.secondScale k) P.σ₂ := by
  have hK := (Choice.K h); extract_choice_bounds h
  have hC : Lower (P.RoutingDataIndex * 2 ^ P.l₂ / k.K) (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ + P.l₂ - g.ν) :=
    Lower.isBetweenAt_of_affine (Lower.mul (Exact2.lo ‹_›) (Lower.two_pow _)) ‹Upper k.K g.ν› (by omega) (by clear * - h; simplify_choice_constraints h)
  have hC' : Lower (P.thirdScaleBound * 2 ^ P.l₂ / k.K) (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ + P.l₂ - g.ν) :=
    Lower.isBetweenAt_of_affine (Lower.mul (Exact2.lo ‹_›) (Lower.two_pow _)) ‹Upper k.K g.ν› (by omega) (by clear * - h; simplify_choice_constraints h)
  dsimp only [GadgetParams.AdmissibleScale, gadgetParams]
  exact ⟨by prove_choice_size_bound h, by prove_choice_size_bound h⟩
theorem second_combined_count_bound :
    2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.FirstLayer k) * 2 ^ P.T₂)) ≤ P.localScale * (2 ^ (k.a * P.I₂ + 1) * P.γ₂) := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem second_scaled_n_two_bound : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.firstScaleBound * 2 ^ (k.a * P.I₂ + 1) := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem class_counts_le_two_pow_Lambda : ∀ b, 2 * (P.sideBound b * (2 ^ (k.a * P.I₂ + 1) + card (P.SecondLayer k)) + P.firstLayerVolume k + 1) ≤ 2 ^ P.Λ := by
  extract_choice_bounds h; intro b; cases b <;> simp only [ParameterSet.sideBound, cond] <;> prove_choice_size_bound h
theorem scaled_n_two_lt_two_pow_Lambda : P.secondScale k < 2 ^ P.Λ := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem q_two_le_two_pow_Lambda : P.q₂ k ≤ 2 ^ P.Λ := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem scaled_sigma_two_le_sigma_three_mul : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.sizeFactor * 2 ^ P.T) := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem ambient_cost_le_x_two : (P.W₀ + P.sizeFactor + 1) * P.T ^ 5 ≤ P.x₂ := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem x_two_le_two_pow_T : P.x₂ ≤ 2 ^ P.T := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem W_zero_mul_scaled_n_two_le_two_pow_T : P.W₀ * P.secondScale k ≤ 2 ^ P.T := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem c_add_scaled_cost_le_c_two : P.c + P.firstCost k * 2 ^ P.T ≤ P.c₂ := by
  extract_choice_bounds h; prove_choice_size_bound h

theorem dist2 : P.D₁ * P.secondGadgetSize k + P.secondGadgetSize k < 2 ^ P.d := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem two_pow_d_le_D : 2 ^ P.d ≤ P.D := by
  exact (Choice.scale2 h).D.lo
theorem last_stage_size_bound : card (P.SecondLayer k) + (P.totalDepth k + 1) * (P.d + 1) + 3 ≤ P.levelStepCount := by
  extract_choice_bounds h; have := Choice.last_stage_index_upper_bound h; prove_choice_size_bound h
theorem twice_combined_width_bound : 2 * P.blockCost ≤ P.W₃ * 2 ^ (2 * P.levelStepCount) := by
  extract_choice_bounds h; have := Choice.combined_width_upper_bound h
  apply le_of_bounds (by solve_dependence_goals) (by solve_bound_goals)
  clear * - h; have := (Choice.sc h).w₃; simplify_choice_constraints h
theorem combined_cost_le_second_height : P.c + (P.firstCost k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.blockCost * P.levelStepCount + 1) * 2 ^ P.T + P.s ≤ P.secondScaleBound := by
  extract_choice_bounds h; have := Choice.p_two_capital_S_upper_bound h; prove_choice_size_bound h

end AuxiliaryTheory.SignedSumProduct.Choice
