/- Reading edition
Combines exponential estimates for the chosen parameters to bound derived counts and the
size, advice and other components of successive parameter records.
-/

module

public import P.Auxiliary.C.ChoiceSmallnessAndIndexCardinalities

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Choice
open Log2 FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)

variable {k : ConstParams} {choiceData : AuxConstants} {P : ParameterSet} {g : AuxiliaryParameters} (h : Choice k choiceData P g)
include h

theorem n_one_upper_bound : Upper P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold ParameterSet.n₁
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem n_one_lower_bound : Lower P.n₁ (g.Γ + g.p + P.T) := by
  have : Lower (0 + 3) 0 := .of_one_le (by omega)
  unfold ParameterSet.n₁
  collect_choice_parameters h
  weaken_choice_estimate h
theorem y_two_upper_bound : Upper (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold ParameterSet.y₂
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem y_two_lower_bound : Lower (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  have : Lower (k.a * P.I₁ + 2) 0 := .of_one_le (by omega)
  have : Lower P.q₁ 0 := .of_one_le (by simplify_choice_constraints h)
  have := Lower.size2 (2 ^ (P.l + 1))
  unfold ParameterSet.y₂
  collect_choice_parameters h
  weaken_choice_estimate h
theorem first_factor_cost_upper_bound : Upper (P.firstGadgetSize k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold ParameterSet.firstGadgetSize
  collect_choice_parameters h
  weaken_choice_upper_bound h

theorem n_two_upper_bound : Upper (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.y_two_upper_bound
  unfold ParameterSet.n₂
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem n_two_lower_bound : Lower (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  have := h.y_two_lower_bound
  have : Lower (P.α k + 3) 0 := .of_one_le (by omega)
  unfold ParameterSet.n₂
  weaken_choice_estimate h
theorem scaled_n_two_upper_bound : Upper (P.secondScale k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.n_two_upper_bound
  unfold ParameterSet.secondScale
  weaken_choice_upper_bound h
theorem second_factor_cost_upper_bound : Upper (P.secondGadgetSize k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold ParameterSet.secondGadgetSize
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem q_two_upper_bound : Upper (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold ParameterSet.q₂
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem scaled_index_count_upper_bound : Upper (P.firstLayerVolume k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.combined_index_card_upper_bound
  unfold ParameterSet.firstLayerVolume
  weaken_choice_upper_bound h
theorem combined_count_upper_bound : Upper (P.secondVolume k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  have := h.scaled_index_count_upper_bound
  have := h.scaled_n_two_upper_bound
  unfold ParameterSet.secondVolume
  weaken_choice_upper_bound h
omit h in
theorem combined_count_lower_bound : Lower (P.secondVolume k) (P.l + 1) := by
  unfold ParameterSet.secondVolume ParameterSet.firstLayerVolume
  exact combined_index_card_lower_bound.of_le2 ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (Nat.le_add_left ..))
theorem combined_count_dim_upper_bound : Upper (size2 (P.secondVolume k)) (3 * g.ν) := h.combined_count_upper_bound.size2 (h.small (by simplify_choice_constraints h))
theorem false_branch_upper_bound : Upper (P.budget k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  have := h.q_two_upper_bound; have := h.scaled_n_two_upper_bound; have := h.second_index_card_upper_bound; have := h.scaled_index_count_upper_bound
  simp only [ParameterSet.budget, ParameterSet.sideBound, Bool.cond_false]
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem true_branch_upper_bound : Upper (P.budget k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  have := h.q_two_upper_bound; have := h.scaled_n_two_upper_bound; have := h.second_index_card_upper_bound; have := h.scaled_index_count_upper_bound
  simp only [ParameterSet.budget, ParameterSet.sideBound, Bool.cond_true]
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem combined_width_upper_bound : Upper P.blockCost (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold ParameterSet.blockCost
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem initial_cost_upper_bound : Upper (P.firstCost k) (g.Ω + g.ζ + 3 * g.ν) := by
  have := h.base_index_card_exact_power; have := h.first_index_card_upper_bound
  unfold ParameterSet.firstCost
  weaken_choice_upper_bound h

macro "extract_choice_bounds " h:ident : tactic => `(tactic|
  (collect_choice_parameters $h
   have := Choice.first_index_card_upper_bound $h; have := Choice.first_aux_index_card_upper_bound $h; have := Choice.combined_index_card_upper_bound $h; have := Choice.second_index_card_upper_bound $h
   have := Choice.base_index_card_exact_power $h; have := Choice.n_one_upper_bound $h; have := Choice.n_one_lower_bound $h; have := Choice.y_two_upper_bound $h
   have := Choice.y_two_lower_bound $h; have := Choice.first_factor_cost_upper_bound $h; have := Choice.n_two_upper_bound $h; have := Choice.n_two_lower_bound $h
   have := Choice.scaled_n_two_upper_bound $h; have := Choice.second_factor_cost_upper_bound $h; have := Choice.q_two_upper_bound $h; have := Choice.scaled_index_count_upper_bound $h
   have := Choice.combined_count_upper_bound $h; have := Choice.combined_width_upper_bound $h; have := Choice.initial_cost_upper_bound $h))

theorem p_two_size_upper_bound : Upper (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  have := h.false_branch_upper_bound; have := h.true_branch_upper_bound
  simp only [ParameterSet.p₂]
  extract_choice_bounds h
  weaken_choice_upper_bound h
theorem p_two_advice_upper_bound : Upper (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [ParameterSet.p₂]
  extract_choice_bounds h
  weaken_choice_upper_bound h
theorem p_two_capital_S_upper_bound : Upper (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [ParameterSet.p₂]
  extract_choice_bounds h
  weaken_choice_upper_bound h
theorem pre_cm_upper_bound : Upper (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  change Upper (0 + (0 + P.blockCost * P.levelStepCount)) _
  extract_choice_bounds h
  weaken_choice_upper_bound h
theorem pre_size_upper_bound : Upper (P.pre k).s (g.Ω + 4 * g.ζ) := by
  have := h.p_two_size_upper_bound
  change Upper (P.firstCost k + ((P.p₂ k).s + 10 * (P.blockCost * P.levelStepCount + 1))) _
  extract_choice_bounds h
  weaken_choice_upper_bound h
theorem pre_advice_upper_bound : Upper (P.pre k).α (g.w₀ + 9 * g.τ) := by
  have := h.p_two_advice_upper_bound
  change Upper (0 + ((P.p₂ k).α + 0)) _
  weaken_choice_upper_bound h
theorem pre_capital_S_upper_bound : Upper (P.pre k).S (g.Ω + 4 * g.ζ) := by
  have := h.p_two_capital_S_upper_bound
  change Upper (P.firstCost k + ((P.p₂ k).S + (P.blockCost * P.levelStepCount + 1))) _
  extract_choice_bounds h
  weaken_choice_upper_bound h

theorem final_depth_upper_bound : Upper (P.p k choiceData).f670928 (g.ζ + g.ν) := by
  change Upper (3 * P.logT + 0 + (3 * P.logT + 0 + P.lam) + 0) _
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem final_cm_upper_bound : Upper (P.p k choiceData).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  have := h.pre_capital_S_upper_bound; have := h.pre_cm_upper_bound; have := h.combined_count_dim_upper_bound
  change Upper (choiceData.C₂ * choiceData.K * P.logT * P.v * size2 (2 ^ (P.l + 1)) + 0 + (choiceData.C₂ * choiceData.K * P.logT * P.v * size2 (P.secondVolume k) + 0 +
    P.z ^ 2 * P.lam * choiceData.K * P.v) + ((P.pre k).S + (P.pre k).cm)) _
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem final_size_upper_bound : Upper (P.p k choiceData).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  have := h.pre_capital_S_upper_bound; have := h.pre_size_upper_bound; have := h.combined_count_dim_upper_bound
  change Upper (choiceData.C₂ * choiceData.K * P.logT * P.v * size2 (2 ^ (P.l + 1)) + 0 + (choiceData.C₂ * choiceData.K * P.logT * P.v * size2 (P.secondVolume k) + 0 +
    P.z ^ 2 * P.lam * choiceData.K * P.v * (P.kt + 1) ^ 2) + ((P.pre k).s + (P.pre k).S)) _
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem final_advice_upper_bound : Upper (P.p k choiceData).α (g.p + 12 * g.τ) := by
  have := h.pre_advice_upper_bound
  have : Upper (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) := (h.scale2.v.up.isBetweenAt_of_affine (.two_pow _)).mono (by simplify_choice_constraints h)
  have : Upper (P.v / P.secondVolume k) (g.p + 5 * g.ζ) := (h.scale2.v.up.isBetweenAt_of_affine combined_count_lower_bound).mono (by simplify_choice_constraints h)
  change Upper (0 + P.v / 2 ^ (P.l + 1) * (P.T + P.T + P.T) ^ 11 + (0 + P.v / P.secondVolume k * (P.T + P.T + P.T) ^ 11 + 0) +
    (P.pre k).α) _
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem final_capital_S_upper_bound : Upper (P.p k choiceData).S (g.Ω + 9 * g.ζ) := by
  change Upper (choiceData.C₂ * P.logT * P.v + 0 + (choiceData.C₂ * P.logT * P.v + 0 + P.z ^ 2 * P.lam * P.v) + 0) _
  collect_choice_parameters h
  weaken_choice_upper_bound h

theorem last_stage_index_upper_bound : Upper (P.totalDepth k) (10 * g.ζ + 3 * g.ν) := by
  unfold ParameterSet.totalDepth ParameterSet.i₁ ParameterSet.k₁
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem r_upper_bound : Upper (P.r k choiceData) (12 * g.ζ) := by
  have := h.last_stage_index_upper_bound; have := h.final_depth_upper_bound
  unfold ParameterSet.r
  collect_choice_parameters h
  weaken_choice_upper_bound h

end AuxiliaryTheory.SignedSumProduct.Choice
