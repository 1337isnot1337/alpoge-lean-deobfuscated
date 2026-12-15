/- Reading edition
Combines layout cardinality estimates, frame height bounds and construction costs to
verify the assembled parameter conditions for maps with bounded integer components.
-/

module

public import P.Auxiliary.F.FirstStageChoiceInequalities

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Choice
open Log2 FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)

variable {k : ConstParams} {choiceData : AuxConstants} {P : ParameterSet} {g : AuxiliaryParameters} (h : Choice k choiceData P g)
include h

section
variable (ε ψ cn)

theorem layout_cell_card_upper_bound : Upper (card (P.toLayout k ε ψ cn).Cell2) (P.b + g.p) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact h.scale2.H.up.mul h.scale2.π.up
theorem layout_aux_card_upper_bound : Upper (card (P.toLayout k ε ψ cn).AuxIndex) (g.R + 2) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  change Upper (P.baseScale2 + (P.firstRadius + P.layoutScale)) _
  split_choice_cases h
  weaken_choice_upper_bound h
omit h in
theorem layout_remainder_card_eq : card (P.toLayout k ε ψ cn).RestIndex = P.H * (P.π * 2 ^ P.l) := by simp
theorem layout_remainder_card_upper_bound : Upper (card (P.toLayout k ε ψ cn).RestIndex) (g.Ω + 10 * g.ζ) := by
  rw [layout_remainder_card_eq]
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem layout_remainder_card_lower_bound : Lower (card (P.toLayout k ε ψ cn).RestIndex) (g.Ω + 9 * g.ζ + g.ν) := by
  have : Lower P.H (P.b - 1) := by
    have e : P.H + 1 = 2 ^ (P.b - 1) * 2 := by rw [h.scale2.H, ← pow_succ, Nat.sub_add_cancel (by simplify_choice_constraints h)]
    have := Nat.two_pow_pos (P.b - 1)
    unfold Lower
    omega
  rw [layout_remainder_card_eq]
  split_choice_cases h
  weaken_choice_estimate h
theorem layout_rank_card_upper_bound : Upper (card (P.toLayout k ε ψ cn).Place2) (g.Ω + 11 * g.ζ) := by
  have e : card (P.toLayout k ε ψ cn).Place2 = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.layoutScale) := by simp
  rw [e]
  split_choice_cases h
  weaken_choice_upper_bound h
theorem layout_stage_card_upper_bound : Upper (card (P.toLayout k ε ψ cn).GateVarIndex) (g.p + 2 * g.τ) := by
  have e : card (P.toLayout k ε ψ cn).GateVarIndex = card P.BlockIndex * card (P.FirstGadget k) +
      (card P.BlockIndex * card (P.FirstSlots k) + (P.π + (P.baseScale2 + (P.firstRadius * 2 + P.layoutScale)))) * (2 + (P.T + P.T)) := by
    simp only [Fintype.card_sum, Fintype.card_prod P.BlockIndex, Fintype.card_prod (P.toLayout k ε ψ cn).PortIndex,
      Fintype.card_prod (Fin P.firstRadius), Fintype.card_fin, Fintype.card_bool]
  rw [e]
  extract_choice_bounds h
  weaken_choice_upper_bound h
end

omit h in
theorem last_stage_index_lt_r : P.totalDepth k < P.r k choiceData := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..)

omit h in
theorem frame_height_eq_h_of_last_stage_le {j : ℕ} (hj : P.totalDepth k ≤ j) : (P.Frame2 k).H j = P.h := by
  have : P.i₁ k ≤ P.totalDepth k := Nat.le_add_right ..
  simp only [ParameterSet.Frame2]
  split_ifs <;> omega

theorem frame_height_lt_two_pow_w (j : ℕ) : (P.Frame2 k).H j < 2 ^ P.w := by
  simp only [ParameterSet.Frame2]
  collect_choice_parameters h
  split_ifs <;> prove_choice_size_bound h

omit h in
theorem abs_decoded_int_le_two_pow (d : ℕ) (v : Fin (d + 1) → F) : |(centeredExponentDecoder d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  have : (Comp.binaryEncode v : ℤ) < 2 ^ (d + 1) := by exact_mod_cast Comp.binaryEncode_lt_two_pow v
  rw [centeredExponentDecoder, abs_le]
  push_cast
  omega

theorem construction_within_bounds {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.combinedValue k choiceData φ).withinBounds P.D 0 (P.r k choiceData) :=
  (Val.block_withinBounds hφ (Nat.zero_le _) le_rfl).sum2
    (Val.block_withinBounds (fun v => h.scale2.D ▸ abs_decoded_int_le_two_pow P.d v) le_rfl ((Nat.zero_add _).trans_le last_stage_index_lt_r))

theorem construction_index_capacity_bound (φ) : card (P.combinedValue k choiceData φ).Index7 * 2 ^ (P.combinedValue k choiceData φ).a ≤ 2 ^ P.branchSize := by
  have hCardEqRank : card (P.combinedValue k choiceData φ).Index7 = P.r k choiceData := by
    change card (Fin ((P.H + 1) * (P.p k choiceData).f670928) ⊕ Fin (P.totalDepth k + 1)) = _
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm, ParameterSet.r]
  refine le_of_pow_bounds ((hCardEqRank ▸ h.r_upper_bound).mul (.two_pow _)) (.two_pow _) ?_
  change 12 * g.ζ + (8 * P.n + 8 + (P.d + 1)) ≤ _
  rw [h.lin.branchSize]
  split_choice_cases h
  prove_choice_size_bound h

theorem h_div_D_upper_bound : Upper (P.h / P.D) (g.Ω + P.T) := (h.h_upper_bound.isBetweenAt_of_affine h.scale2.D.lo).mono (by simplify_choice_constraints h)
theorem index_width_upper_bound : Upper P.branchSize (74 * g.ζ) := h.lin.branchSize ▸ h.scale2.kt.up
theorem two_pow_index_width_upper_bound : Upper (2 ^ P.branchSize) g.Ω := (Upper.two_pow _).mono (by have := h.sc.kt; simplify_choice_constraints h)
theorem w_upper_bound : Upper P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  collect_choice_parameters h
  weaken_choice_upper_bound h

section
variable (ε ψ cn)

local macro "use_choice_estimates" : tactic => `(tactic|
  (extract_choice_bounds h
   have := h.layout_cell_card_upper_bound ε ψ cn; have := h.layout_aux_card_upper_bound ε ψ cn; have := h.layout_remainder_card_upper_bound ε ψ cn; have := h.layout_rank_card_upper_bound ε ψ cn
   have := h.layout_stage_card_upper_bound ε ψ cn; have := h.h_div_D_upper_bound; have := h.index_width_upper_bound; have := h.two_pow_index_width_upper_bound; have := h.w_upper_bound
   have := h.pre_capital_S_upper_bound; have := h.pre_cm_upper_bound; have := h.final_cm_upper_bound; have := h.final_size_upper_bound; have := h.final_advice_upper_bound; have := h.r_upper_bound))

theorem layout_cost_le_first_size : (P.k₀ + (P.H + 1) * (card (P.toLayout k ε ψ cn).GateVarIndex + 1) +
    (k.cp * P.q ^ 2 + 1) * (card (P.toLayout k ε ψ cn).Cell2 + 1)) * P.T ^ 5 ≤ P.primeScale := by
  use_choice_estimates
  prove_choice_size_bound h
theorem final_S_le_layout_remainder_card : (P.p k choiceData).S ≤ card (P.toLayout k ε ψ cn).RestIndex := le_of_pow_bounds h.final_capital_S_upper_bound (h.layout_remainder_card_lower_bound ε ψ cn) (by omega)
theorem triple_form_cost_le_size_bound : 20 * P.primeScale * P.T ^ 4 + (P.H + 1) * ((P.p k choiceData).s + card (P.toLayout k ε ψ cn).RestIndex) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.toLayout k ε ψ cn).Cell2 +
      (P.l + 2) * card (P.toLayout k ε ψ cn).AuxIndex) ≤ P.finalScale := by
  use_choice_estimates
  prove_choice_size_bound h
theorem scaled_size_add_D_lt_two_pow_w : (10 ^ 5 * (P.finalScale + 2 ^ P.branchSize) * (P.branchSize + 1) ^ 3 + 1) * 2 ^ (P.branchSize + P.T) + P.D < 2 ^ P.w := by
  have kt := h.sc.kt
  have := h.index_width_upper_bound; have := h.two_pow_index_width_upper_bound
  split_choice_cases h
  apply lt_of_exponent_lt
  · solve_dependence_goals
  · solve_bound_goals
  · clear * - h kt
    simplify_choice_constraints h
theorem exists_endpoint_routing_check : 10 ^ 7 * (10 ^ 5 * (P.finalScale + 2 ^ P.branchSize) * (P.branchSize + 1) ^ 4 +
    P.r k choiceData * (P.T + P.r k choiceData + 1) * (P.w + P.r k choiceData + 1) + P.h₀ + card (P.toLayout k ε ψ cn).Place2 + P.T) ≤ P.y := by
  use_choice_estimates
  prove_choice_size_bound h
theorem advice_cost_le_layout_capacity : 3 * P.primeScale * P.T ^ 2 + (P.H + 1) * (P.p k choiceData).α + P.T ≤ 2 ^ (P.l + 1) * P.layoutScale := by
  have := h.final_advice_upper_bound
  collect_choice_parameters h
  prove_choice_size_bound h
theorem h_div_D_add_one_le_c_one : P.h / P.D + 1 ≤ P.c₁ := le_of_pow_bounds (h.h_div_D_upper_bound.add .one2) h.scale2.c₁.lo (by simplify_choice_constraints h)
theorem layout_input_count_le_g : (P.k₀ + card (P.toLayout k ε ψ cn).AuxIndex * 2 ^ (P.l + 1) + card (P.toLayout k ε ψ cn).Cell2 * 2 ^ P.l) * 2 ^ P.T ≤
    P.g := by
  use_choice_estimates
  prove_choice_size_bound h
theorem scaled_first_cost_add_m_three_le_m_one : card P.BlockIndex * (card (P.FirstSlots k) * 2 ^ (P.l + 1) + P.firstGadgetSize k) * 2 ^ P.T + P.m₃ ≤ P.m₁ := by
  extract_choice_bounds h
  prove_choice_size_bound h
theorem scaled_g_add_m_one_le_c : (P.H + 3) * (P.g + P.m₁) ≤ P.c := by
  collect_choice_parameters h
  prove_choice_size_bound h
theorem combined_cm_cost_le_m_three : ((P.pre k).S + (P.pre k).cm + (P.p k choiceData).cm) * 2 ^ P.T + P.h / P.D + 1 ≤ P.m₃ := by
  have := h.pre_capital_S_upper_bound; have := h.pre_cm_upper_bound; have := h.final_cm_upper_bound; have := h.h_div_D_upper_bound
  split_choice_cases h
  prove_choice_size_bound h
theorem scaled_g_add_m_three_add_s_le_h : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  have : Lower P.h (g.Ω + 22 * g.ζ + P.T) := (h.scale2.h₀.lo.mul (.two_pow _)).of_le2 (h.h ▸ Nat.le_succ _)
  collect_choice_parameters h
  prove_choice_size_bound h
theorem scaled_assignment_count_le_two_pow_s : 64 * P.r k choiceData * 2 ^ (card (P.toLayout k ε ψ cn).Cell2 * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  refine le_of_pow_bounds (((Upper.of_nat2 _ : Upper 64 64).mul h.r_upper_bound).mul (.two_pow _)) (.two_pow _) ?_
  use_choice_estimates
  prove_choice_size_bound h
theorem total_count_lt_two_pow_Delta : 4 * P.r k choiceData * (2 * (P.D * P.h) + 1) ^ P.r k choiceData *
    2 ^ ((P.k₀ + card (P.toLayout k ε ψ cn).AuxIndex * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k choiceData + card (P.toLayout k ε ψ cn).Cell2 * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  use_choice_estimates
  have range : Upper (2 * (P.D * P.h) + 1) P.w := by weaken_choice_upper_bound h
  have count : Upper (P.h + P.r k choiceData + card (P.toLayout k ε ψ cn).Cell2 * 2 ^ P.l * 2 ^ P.T + 9) P.w := by weaken_choice_upper_bound h
  refine lt_of_exponent_lt (((((Upper.of_nat2 _ : Upper 4 4).mul h.r_upper_bound).mul (range.pow _)).mul (.two_pow _)).mul count) (.two_pow _) ?_
  prove_choice_size_bound h
end

theorem chosen_parameters_satisfy_conditions (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : CellContradictionBounds (P.toLayout k ε ψ cn) (P.combinedValue k choiceData φ) (P.Frame2 k) (P.p k choiceData) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k choiceData) P.h P.h₀ P.primeScale (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.firstGadgetSize k)
    P.g P.m₁ P.m₃ P.branchSize P.w P.finalScale where
  hr := rfl
  hh := h.h
  H0 := by simp [ParameterSet.Frame2]
  H1 := frame_height_eq_h_of_last_stage_le le_rfl
  H2 := frame_height_eq_h_of_last_stage_le (Nat.le_sub_one_of_lt last_stage_index_lt_r)
  Hw := h.frame_height_lt_two_pow_w
  ok := h.construction_within_bounds hφ
  b1 := h.construction_index_capacity_bound φ
  b2 := lt_of_exponent_lt (Upper.eq_zero_of_zsmul_eq_zero.mul h.scale2.D.up) (.two_pow _) (by have := h.sc.kt; simplify_choice_constraints h)
  cells := h.H_succ_le_two_pow_b
  ten_pow_eight_le_T := h.ten_pow_eight_le_T
  b_le_T2 := h.b_le_T
  x1 := h.layout_cost_le_first_size ε ψ cn
  scaled_C_zero_add_beta_le_C_zero_aux := h.first_size_le_two_pow_T
  faces := h.final_S_le_layout_remainder_card ε ψ cn
  size := h.triple_form_cost_le_size_bound ε ψ cn
  hWLowerBound := h.scaled_size_add_D_lt_two_pow_w
  combinedTensor := h.exists_endpoint_routing_check ε ψ cn
  layoutSizeBound := h.advice_cost_le_layout_capacity
  c1 := h.h_div_D_add_one_le_c_one
  g1 := h.layout_input_count_le_g ε ψ cn
  parameterBound := h.scaled_first_cost_add_m_three_le_m_one
  heightCostBound := h.scaled_g_add_m_one_le_c
  massBound2 := h.combined_cm_cost_le_m_three
  auxiliaryBound3 := h.scaled_g_add_m_three_add_s_le_h
  acc := h.scaled_assignment_count_le_two_pow_s ε ψ cn
  auxiliary_structure_of_components := h.total_count_lt_two_pow_Delta ε ψ cn

end AuxiliaryTheory.SignedSumProduct.Choice
