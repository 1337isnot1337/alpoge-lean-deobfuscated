/- Reading edition
Verifies inequalities among the final-stage constants, such as polynomial bounds in T
against powers of two and growth relations between n, D, v and auxiliary scales.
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

theorem one_le_C_zero : 1 ≤ P.C₀ := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem scaled_C_zero_add_beta_le_C_zero_aux : 32 * (choiceData.x + 1 + 1) * (P.C₀ + choiceData.β) ≤ P.C₀' := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem cubic_constant_bound_le_n : choiceData.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem Delta_le_v_zero_mul_two_pow_T : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem n_pos : 0 < P.n := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem n_le_T : P.n ≤ P.T := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem scaled_h_le_C_zero_mul_capacity : 256 * choiceData.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem scaled_C_sq_le_C_zero : 512 * choiceData.C ^ 2 ≤ P.C₀ := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem scaled_C_sq_bound_le_C_zero_aux : 256 * choiceData.C ^ 2 * (choiceData.x + 2) * (P.C₀ + choiceData.β) ≤ P.C₀' := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem constant_sum_mul_n_le_D : (P.C₀ + P.C₀' + choiceData.β) * P.n ≤ P.D := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem triple_T_pow_le_two_pow_l_succ : (P.T + P.T + P.T) ^ choiceData.C₂ ≤ 2 ^ (P.l + 1) := by
  refine le_of_bounds ((Choice.triple_T_upper_bound h).pow _) (Lower.two_pow _) ?_
  have := (Choice.lin h).l; omega
theorem scaled_index_count_le_v : (card P.BlockIndex * card (P.FirstSlots k) + (P.π + (P.baseScale2 + (P.firstRadius * 2 + P.layoutScale)))) * 2 ^ (P.l + 1) ≤ P.v := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem three_quarter_pow_mul_l_capacity_le_v : 2 ^ (3 * P.T / 4 + choiceData.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  refine le_of_bounds (Upper.mul (Upper.two_pow _) (Upper.two_pow _)) (Choice.scale2 h).v.lo ?_
  have := (Choice.sc h).hParameterSumBound; simplify_choice_constraints h
theorem C_two_mul_v_zero_le_v : choiceData.C₂ * P.v₀ ≤ P.v := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem C_two_mul_v_le_two_pow_T : choiceData.C₂ * P.v ≤ 2 ^ P.T := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem triple_T_pow_le_combined_count : (P.T + P.T + P.T) ^ choiceData.C₂ ≤ P.secondVolume k := by
  refine le_of_bounds ((Choice.triple_T_upper_bound h).pow _) Choice.combined_count_lower_bound ?_
  have := (Choice.lin h).l; omega
theorem ambient_mul_combined_count_le_v : (P.W₀ + P.sizeFactor) * P.secondVolume k ≤ P.v := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem three_quarter_pow_mul_count_le_v : 2 ^ (3 * P.T / 4 + choiceData.C₂) * P.secondVolume k ≤ P.v := by
  refine le_of_bounds (Upper.mul (Upper.two_pow _) (Choice.combined_count_upper_bound h)) (Choice.scale2 h).v.lo ?_
  have := (Choice.sc h).hParameterSumBound; simplify_choice_constraints h
theorem encoding_length_le_T : P.levelStepCount ≤ P.T := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem encoding_length_sq_le_z_pow : P.levelStepCount ^ 2 ≤ P.z ^ choiceData.e' := by
  exact le_of_bounds ((Choice.scale2 h).levelStepCount.up.pow 2) ((Choice.scale2 h).z.lo.pow _) (Choice.sc h).τ
theorem C_three_le_z : choiceData.C₃ ≤ P.z := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem log_T_add_two_pow_le_lam : (Nat.log 2 P.T + 2) ^ choiceData.C₃ ≤ P.lam := by
  exact le_of_bounds ((Choice.log_T_add_two_upper_bound h).pow _) (Choice.scale2 h).lam.lo (Choice.sc h).ζ
theorem scaled_n_add_log_sq_le_kt : choiceData.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem W_three_encoding_cost_le_v : P.W₃ * 2 ^ (2 * P.levelStepCount) * (P.levelStepCount + 1) ≤ P.v := by
  refine le_of_bounds (Upper.mul (Upper.mul (Choice.scale2 h).W₃.up (Upper.two_pow _)) (Upper.add (Choice.scale2 h).levelStepCount.up Upper.one2))
    (Choice.scale2 h).v.lo ?_
  have := (Choice.sc h).w₃; simplify_choice_constraints h
theorem half_T_encoding_cost_le_v : 2 ^ (P.T / 2 + 2 * P.levelStepCount + P.kt) * P.T ^ choiceData.C₃ ≤ P.v := by
  have hτ : choiceData.C₃ * (g.τ + 16) ≤ choiceData.C₃ * (2 * g.τ) := Nat.mul_le_mul_left _ (by simplify_choice_constraints h)
  refine le_of_bounds (Upper.mul (Upper.two_pow _) ((Choice.T_upper_bound h).pow _)) (Choice.scale2 h).v.lo ?_
  have := (Choice.sc h).hParameterSumBound; have := (Choice.sc h).kt; simplify_choice_constraints h
theorem C_three_mul_v_zero_le_v : choiceData.C₃ * P.v₀ ≤ P.v := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem z_sq_mul_lam_mul_v_le_two_pow_T : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  extract_choice_bounds h; prove_choice_size_bound h
theorem two_le_encoding_length : 2 ≤ P.levelStepCount := by
  extract_choice_bounds h; prove_choice_size_bound h

end AuxiliaryTheory.SignedSumProduct.Choice
