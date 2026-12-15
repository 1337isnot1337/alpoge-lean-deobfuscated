/- Reading edition
Proves logarithmic-scale upper and lower bounds on derived quantities such as layer sizes,
gadget sizes, branch budgets, stage costs and final depth, by unfolding definitions and
combining earlier bounds.
-/

module
public import P.Auxiliary.P.ParameterSmallnessAndGrowthPart2
import P.Auxiliary.B.BoxBudgetConversionsAndCompositionPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Choice
open Log2 FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)

variable {k : ConstParams} {choiceData : AuxConstants} {P : ParameterSet} {g : AuxiliaryParameters} (h : Choice k choiceData P g)
include h

theorem n_one_upper_bound : Upper P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold ParameterSet.n₁; collect_choice_parameters h; weaken_choice_upper_bound h
theorem n_one_lower_bound : Lower P.n₁ (g.Γ + g.p + P.T) := by
  unfold ParameterSet.n₁; collect_choice_parameters h
  have : Lower (0 + 3) 0 := Lower.of_one_le (by omega)
  weaken_choice_estimate h
theorem y_two_upper_bound : Upper (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold ParameterSet.y₂; collect_choice_parameters h; weaken_choice_upper_bound h
theorem y_two_lower_bound : Lower (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  unfold ParameterSet.y₂; collect_choice_parameters h
  have := Lower.size2 (2 ^ (P.l + 1))
  have : Lower (k.a * P.I₁ + 2) 0 := Lower.of_one_le (by omega)
  have : Lower P.q₁ 0 := Lower.of_one_le (by have := h.lin.q₁; have := h.sc.hParameterSumBound; omega)
  weaken_choice_estimate h
theorem first_factor_cost_upper_bound : Upper (P.firstGadgetSize k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold ParameterSet.firstGadgetSize; collect_choice_parameters h; weaken_choice_upper_bound h

theorem n_two_upper_bound : Upper (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold ParameterSet.n₂; collect_choice_parameters h; have := y_two_upper_bound h; weaken_choice_upper_bound h
theorem n_two_lower_bound : Lower (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  unfold ParameterSet.n₂; collect_choice_parameters h
  have := y_two_lower_bound h
  have : Lower (P.α k + 3) 0 := Lower.of_one_le (by omega)
  weaken_choice_estimate h
theorem scaled_n_two_upper_bound : Upper (P.secondScale k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold ParameterSet.secondScale; collect_choice_parameters h; have := n_two_upper_bound h; weaken_choice_upper_bound h
theorem second_factor_cost_upper_bound : Upper (P.secondGadgetSize k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold ParameterSet.secondGadgetSize; collect_choice_parameters h; weaken_choice_upper_bound h
theorem q_two_upper_bound : Upper (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold ParameterSet.q₂; collect_choice_parameters h; weaken_choice_upper_bound h
theorem scaled_index_count_upper_bound : Upper (P.firstLayerVolume k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  unfold ParameterSet.firstLayerVolume; collect_choice_parameters h; have := combined_index_card_upper_bound h; weaken_choice_upper_bound h
theorem combined_count_upper_bound : Upper (P.secondVolume k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  unfold ParameterSet.secondVolume; collect_choice_parameters h; have := scaled_index_count_upper_bound h; have := scaled_n_two_upper_bound h; weaken_choice_upper_bound h
omit h in
theorem combined_count_lower_bound : Lower (P.secondVolume k) (P.l + 1) := by
  unfold ParameterSet.secondVolume ParameterSet.firstLayerVolume
  exact Lower.of_le2 (Lower.of_le2 combined_index_card_lower_bound (Nat.le_mul_of_pos_left _ (by positivity))) (Nat.le_add_left _ _)
theorem combined_count_dim_upper_bound : Upper (size2 (P.secondVolume k)) (3 * g.ν) := by
  exact Upper.size2 (combined_count_upper_bound h) (small h (by simplify_choice_constraints h))
theorem false_branch_upper_bound : Upper (P.budget k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  simp only [ParameterSet.budget, ParameterSet.sideBound, cond]; collect_choice_parameters h
  have := q_two_upper_bound h; have := scaled_n_two_upper_bound h; have := second_index_card_upper_bound h; have := scaled_index_count_upper_bound h
  weaken_choice_upper_bound h
theorem true_branch_upper_bound : Upper (P.budget k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  simp only [ParameterSet.budget, ParameterSet.sideBound, cond]; collect_choice_parameters h
  have := q_two_upper_bound h; have := scaled_n_two_upper_bound h; have := second_index_card_upper_bound h; have := scaled_index_count_upper_bound h
  weaken_choice_upper_bound h
theorem combined_width_upper_bound : Upper P.blockCost (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold ParameterSet.blockCost; collect_choice_parameters h; weaken_choice_upper_bound h
theorem initial_cost_upper_bound : Upper (P.firstCost k) (g.Ω + g.ζ + 3 * g.ν) := by
  unfold ParameterSet.firstCost; collect_choice_parameters h; have := base_index_card_exact_power h; have := first_index_card_upper_bound h; weaken_choice_upper_bound h

macro "extract_choice_bounds " h:ident : tactic => `(tactic|
  (collect_choice_parameters $h
   have := Choice.first_index_card_upper_bound $h; have := Choice.first_aux_index_card_upper_bound $h; have := Choice.combined_index_card_upper_bound $h; have := Choice.second_index_card_upper_bound $h
   have := Choice.base_index_card_exact_power $h; have := Choice.n_one_upper_bound $h; have := Choice.n_one_lower_bound $h; have := Choice.y_two_upper_bound $h
   have := Choice.y_two_lower_bound $h; have := Choice.first_factor_cost_upper_bound $h; have := Choice.n_two_upper_bound $h; have := Choice.n_two_lower_bound $h
   have := Choice.scaled_n_two_upper_bound $h; have := Choice.second_factor_cost_upper_bound $h; have := Choice.q_two_upper_bound $h; have := Choice.scaled_index_count_upper_bound $h
   have := Choice.combined_count_upper_bound $h; have := Choice.combined_width_upper_bound $h; have := Choice.initial_cost_upper_bound $h))

theorem p_two_size_upper_bound : Upper (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  simp only [ParameterSet.p₂]; extract_choice_bounds h; have := false_branch_upper_bound h; have := true_branch_upper_bound h; weaken_choice_upper_bound h
theorem p_two_advice_upper_bound : Upper (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [ParameterSet.p₂]; extract_choice_bounds h; weaken_choice_upper_bound h
theorem p_two_capital_S_upper_bound : Upper (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [ParameterSet.p₂]; extract_choice_bounds h; weaken_choice_upper_bound h
theorem pre_cm_upper_bound : Upper (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  simp only [ParameterSet.pre, ParameterSet.p₁, ParameterSet.p₂, ParameterSet.p₃, StageRecursion.add_cm]; extract_choice_bounds h; weaken_choice_upper_bound h
theorem pre_size_upper_bound : Upper (P.pre k).s (g.Ω + 4 * g.ζ) := by
  simp only [ParameterSet.pre, ParameterSet.p₁, ParameterSet.p₃, StageRecursion.add_s]; extract_choice_bounds h; have := p_two_size_upper_bound h; weaken_choice_upper_bound h
theorem pre_advice_upper_bound : Upper (P.pre k).α (g.w₀ + 9 * g.τ) := by
  simp only [ParameterSet.pre, ParameterSet.p₁, ParameterSet.p₃, StageRecursion.add_alpha]; extract_choice_bounds h; have := p_two_advice_upper_bound h; weaken_choice_upper_bound h
theorem pre_capital_S_upper_bound : Upper (P.pre k).S (g.Ω + 4 * g.ζ) := by
  simp only [ParameterSet.pre, ParameterSet.p₁, ParameterSet.p₃, StageRecursion.add_aux_size]; extract_choice_bounds h; have := p_two_capital_S_upper_bound h; weaken_choice_upper_bound h

theorem final_depth_upper_bound : Upper (P.p k choiceData).f670928 (g.ζ + g.ν) := by
  simp only [ParameterSet.p, ParameterSet.boxFinset, ParameterSet.stageCost, ParameterSet.finalCost, spreadBudget, StageRecursion.add_span]; extract_choice_bounds h; weaken_choice_upper_bound h
theorem final_cm_upper_bound : Upper (P.p k choiceData).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  simp only [ParameterSet.p, ParameterSet.boxFinset, ParameterSet.stageCost, ParameterSet.finalCost, spreadBudget, StageRecursion.add_cm]; extract_choice_bounds h
  have := pre_capital_S_upper_bound h; have := pre_cm_upper_bound h; have := combined_count_dim_upper_bound h
  weaken_choice_upper_bound h
theorem final_size_upper_bound : Upper (P.p k choiceData).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  simp only [ParameterSet.p, ParameterSet.boxFinset, ParameterSet.stageCost, ParameterSet.finalCost, spreadBudget, StageRecursion.add_s]; extract_choice_bounds h
  have := pre_capital_S_upper_bound h; have := pre_size_upper_bound h; have := combined_count_dim_upper_bound h
  weaken_choice_upper_bound h
theorem final_advice_upper_bound : Upper (P.p k choiceData).α (g.p + 12 * g.τ) := by
  have a₁ : Upper (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) :=
    (h.scale2.v.up.isBetweenAt_of_affine (Lower.two_pow _)).mono (by simplify_choice_constraints h)
  have a₂ : Upper (P.v / P.secondVolume k) (g.p + 5 * g.ζ) := (h.scale2.v.up.isBetweenAt_of_affine combined_count_lower_bound).mono (by simplify_choice_constraints h)
  simp only [ParameterSet.p, ParameterSet.boxFinset, ParameterSet.stageCost, ParameterSet.finalCost, spreadBudget, StageRecursion.add_alpha]; extract_choice_bounds h
  have := pre_advice_upper_bound h
  weaken_choice_upper_bound h
theorem final_capital_S_upper_bound : Upper (P.p k choiceData).S (g.Ω + 9 * g.ζ) := by
  simp only [ParameterSet.p, ParameterSet.boxFinset, ParameterSet.stageCost, ParameterSet.finalCost, spreadBudget, StageRecursion.add_aux_size]; extract_choice_bounds h; weaken_choice_upper_bound h

theorem last_stage_index_upper_bound : Upper (P.totalDepth k) (10 * g.ζ + 3 * g.ν) := by
  unfold ParameterSet.totalDepth ParameterSet.i₁ ParameterSet.k₁; extract_choice_bounds h; weaken_choice_upper_bound h
theorem r_upper_bound : Upper (P.r k choiceData) (12 * g.ζ) := by
  unfold ParameterSet.r; extract_choice_bounds h; have := last_stage_index_upper_bound h; have := final_depth_upper_bound h; weaken_choice_upper_bound h

end AuxiliaryTheory.SignedSumProduct.Choice
