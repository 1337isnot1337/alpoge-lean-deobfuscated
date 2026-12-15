/- Reading edition
Computes cardinality bounds for the layered layout's index types and verifies frame, value
and budget inequalities, then assembles them into the full cell contradiction bound
record.
-/

module
public import P.Auxiliary.F.FirstStageParameterInequalitiesPart2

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
  simp only [LayeredLayout.Cell2, Fintype.card_prod, Fintype.card_fin]
  exact Upper.mul h.scale2.H.up h.scale2.π.up
theorem layout_aux_card_upper_bound : Upper (card (P.toLayout k ε ψ cn).AuxIndex) (g.R + 2) := by
  simp only [LayeredLayout.AuxIndex, Fintype.card_sum, Fintype.card_fin]
  exact (Upper.add h.scale2.baseScale2.up (Upper.add h.scale2.firstRadius.up h.scale2.layoutScale.up)).mono (by omega)
omit h in
theorem layout_remainder_card_eq : card (P.toLayout k ε ψ cn).RestIndex = P.H * (P.π * 2 ^ P.l) := by
  simp only [LayeredLayout.RestIndex, Fintype.card_prod, Fintype.card_fin, card_binary_vectors]
theorem layout_remainder_card_upper_bound : Upper (card (P.toLayout k ε ψ cn).RestIndex) (g.Ω + 10 * g.ζ) := by
  rw [layout_remainder_card_eq]
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem layout_remainder_card_lower_bound : Lower (card (P.toLayout k ε ψ cn).RestIndex) (g.Ω + 9 * g.ζ + g.ν) := by
  rw [layout_remainder_card_eq]
  collect_choice_parameters h
  have hb : Lower P.H (P.b - 1) := by
    have := h.scale2.H
    unfold Exact2 at this; unfold Lower
    have hb1 : 1 ≤ P.b := by simplify_choice_constraints h
    obtain ⟨c, hc⟩ : ∃ c, P.b = c + 1 := ⟨P.b - 1, by omega⟩
    rw [hc, pow_succ] at this; rw [hc]; simp only [Nat.add_sub_cancel]
    have : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega
  weaken_choice_estimate h
theorem layout_rank_card_upper_bound : Upper (card (P.toLayout k ε ψ cn).Place2) (g.Ω + 11 * g.ζ) := by
  simp only [LayeredLayout.Place2, LayeredLayout.Cell2, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, card_binary_vectors]
  collect_choice_parameters h
  weaken_choice_upper_bound h
theorem layout_stage_card_upper_bound : Upper (card (P.toLayout k ε ψ cn).GateVarIndex) (g.p + 2 * g.τ) := by
  rw [show card (P.toLayout k ε ψ cn).GateVarIndex = card P.BlockIndex * card (P.FirstGadget k) + (card P.BlockIndex * card (P.FirstSlots k) +
      (P.π + (P.baseScale2 + (P.firstRadius * 2 + P.layoutScale)))) * (2 + (P.T + P.T)) by
    simp only [LayeredLayout.GateVarIndex, LayeredLayout.PortIndex, LayeredLayout.CodeBit, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]]
  extract_choice_bounds h
  weaken_choice_upper_bound h
end

omit h in
theorem last_stage_index_lt_r : P.totalDepth k < P.r k choiceData := by
  unfold ParameterSet.r; omega

omit h in
theorem frame_height_eq_h_of_last_stage_le {j : ℕ} (hj : P.totalDepth k ≤ j) : (P.Frame2 k).H j = P.h := by
  simp only [ParameterSet.Frame2, ParameterSet.totalDepth, ParameterSet.i₁] at hj ⊢
  have h1 : ¬ j < 1 + k.e * P.I₁ := by omega
  have h2 : ¬ j < 1 + k.e * P.I₁ + (P.H + 1) * P.k₁ k := by omega
  simp [h1, h2]

theorem frame_height_lt_two_pow_w (j : ℕ) : (P.Frame2 k).H j < 2 ^ P.w := by
  simp only [ParameterSet.Frame2]
  collect_choice_parameters h
  split_ifs
  · prove_choice_size_bound h
  · prove_choice_size_bound h
  · prove_choice_size_bound h
  · prove_choice_size_bound h

omit h in
theorem abs_decoded_int_le_two_pow (d : ℕ) (v : Fin (d + 1) → F) : |(centeredExponentDecoder d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  simp only [centeredExponentDecoder]
  have h1 := Comp.binaryEncode_lt_two_pow v
  rw [pow_succ] at h1
  have h2 : ((Comp.binaryEncode v : ℕ) : ℤ) < 2 ^ d * 2 := by exact_mod_cast h1
  have h3 : (0 : ℤ) ≤ Comp.binaryEncode v := Nat.cast_nonneg _
  push_cast
  rw [abs_le]; constructor <;> linarith

theorem construction_within_bounds {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.combinedValue k choiceData φ).withinBounds P.D 0 (P.r k choiceData) := by
  apply Val.withinBounds.sum2
  · exact Val.block_withinBounds hφ (Nat.zero_le _) (by unfold ParameterSet.r; omega)
  · refine Val.block_withinBounds (fun v => (abs_decoded_int_le_two_pow _ v).trans ?_) le_rfl (by unfold ParameterSet.r; omega)
    exact_mod_cast (le_of_eq (h.scale2.D : P.D = 2 ^ P.d).symm)

theorem construction_index_capacity_bound (φ) : card (P.combinedValue k choiceData φ).Index7 * 2 ^ (P.combinedValue k choiceData φ).a ≤ 2 ^ P.branchSize := by
  have hr : card (P.combinedValue k choiceData φ).Index7 = P.r k choiceData := by
    show card (Fin ((P.H + 1) * (P.p k choiceData).f670928) ⊕ Fin (P.totalDepth k + 1)) = _
    simp only [Fintype.card_sum, Fintype.card_fin, ParameterSet.r]; omega
  rw [hr]
  show P.r k choiceData * 2 ^ ((8 * P.n + 8) + (P.d + 1)) ≤ 2 ^ P.branchSize
  calc P.r k choiceData * 2 ^ ((8 * P.n + 8) + (P.d + 1)) ≤ 2 ^ (12 * g.ζ) * 2 ^ ((8 * P.n + 8) + (P.d + 1)) :=
        Nat.mul_le_mul_right _ h.r_upper_bound
    _ = 2 ^ (12 * g.ζ + ((8 * P.n + 8) + (P.d + 1))) := by rw [← pow_add]
    _ ≤ 2 ^ P.branchSize := Nat.pow_le_pow_right (by norm_num) ?_
  rw [h.lin.branchSize]
  collect_choice_parameters h
  prove_choice_size_bound h

theorem h_div_D_upper_bound : Upper (P.h / P.D) (g.Ω + P.T) := by
  collect_choice_parameters h
  have := h.scale2.D.lo
  weaken_choice_upper_bound h
theorem index_width_upper_bound : Upper P.branchSize (74 * g.ζ) := by
  rw [h.lin.branchSize]; exact h.scale2.kt.up
theorem two_pow_index_width_upper_bound : Upper (2 ^ P.branchSize) g.Ω := by
  apply (Upper.two_pow _).mono
  rw [h.lin.branchSize]
  have h1 := h.sc.kt.2
  have h2 := h.sc.order.2.2.2.2.2
  omega
theorem w_upper_bound : Upper P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  exact (Upper.mul (Upper.of_le2 (Upper.two_pow 2) (by norm_num : 3 ≤ 2 ^ 2)) h.T_upper_bound).mono (by have := h.sc.order.1; omega)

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
theorem triple_form_cost_le_size_bound : 20 * P.primeScale * P.T ^ 4 + (P.H + 1) * ((P.p k choiceData).s + card (P.toLayout k ε ψ cn).RestIndex) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.toLayout k ε ψ cn).Cell2 +
      (P.l + 2) * card (P.toLayout k ε ψ cn).AuxIndex) ≤ P.finalScale := by
  use_choice_estimates
  prove_choice_size_bound h
theorem scaled_size_add_D_lt_two_pow_w : (10 ^ 5 * (P.finalScale + 2 ^ P.branchSize) * (P.branchSize + 1) ^ 3 + 1) * 2 ^ (P.branchSize + P.T) + P.D < 2 ^ P.w := by
  extract_choice_bounds h
  have := h.index_width_upper_bound; have := h.two_pow_index_width_upper_bound
  apply lt_of_exponent_lt
  · solve_dependence_goals
  · solve_bound_goals
  · clear * - h
    have := h.sc.kt
    simplify_choice_constraints h
theorem exists_endpoint_routing_check : 10 ^ 7 * (10 ^ 5 * (P.finalScale + 2 ^ P.branchSize) * (P.branchSize + 1) ^ 4 +
    P.r k choiceData * (P.T + P.r k choiceData + 1) * (P.w + P.r k choiceData + 1) + P.h₀ + card (P.toLayout k ε ψ cn).Place2 + P.T) ≤ P.y := by
  use_choice_estimates
  prove_choice_size_bound h
theorem advice_cost_le_layout_capacity : 3 * P.primeScale * P.T ^ 2 + (P.H + 1) * (P.p k choiceData).α + P.T ≤ 2 ^ (P.l + 1) * P.layoutScale := by
  extract_choice_bounds h
  have := h.final_advice_upper_bound
  prove_choice_size_bound h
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
  extract_choice_bounds h
  have := h.pre_capital_S_upper_bound; have := h.pre_cm_upper_bound; have := h.final_cm_upper_bound; have := h.h_div_D_upper_bound
  prove_choice_size_bound h
theorem scaled_g_add_m_three_add_s_le_h : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  collect_choice_parameters h
  have hh : Lower P.h (g.Ω + 22 * g.ζ + P.T) := by
    unfold Lower; rw [h.h, (h.scale2.h₀ : P.h₀ = _), ← pow_add]; omega
  prove_choice_size_bound h
theorem scaled_assignment_count_le_two_pow_s : 64 * P.r k choiceData * 2 ^ (card (P.toLayout k ε ψ cn).Cell2 * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  use_choice_estimates
  apply le_of_bounds (Upper.mul (Upper.mul (Upper.of_le2 (Upper.two_pow 6) (by norm_num)) h.r_upper_bound) (Upper.two_pow _)) (Lower.two_pow _)
  prove_choice_size_bound h
theorem total_count_lt_two_pow_Delta : 4 * P.r k choiceData * (2 * (P.D * P.h) + 1) ^ P.r k choiceData *
    2 ^ ((P.k₀ + card (P.toLayout k ε ψ cn).AuxIndex * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k choiceData + card (P.toLayout k ε ψ cn).Cell2 * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  use_choice_estimates
  have hD : Upper (2 * (P.D * P.h) + 1) P.w := by weaken_choice_upper_bound h
  have hc : Upper (P.h + P.r k choiceData + card (P.toLayout k ε ψ cn).Cell2 * 2 ^ P.l * 2 ^ P.T + 9) P.w := by weaken_choice_upper_bound h
  apply lt_of_exponent_lt (Upper.mul (Upper.mul (Upper.mul (Upper.mul (Upper.of_le2 (Upper.two_pow 2) (by norm_num)) h.r_upper_bound) (Upper.pow hD _))
    (Upper.two_pow _)) hc) (Lower.two_pow _)
  prove_choice_size_bound h
end

theorem frame_parameter_bounds (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : CellContradictionBounds (P.toLayout k ε ψ cn) (P.combinedValue k choiceData φ) (P.Frame2 k) (P.p k choiceData) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k choiceData) P.h P.h₀ P.primeScale (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.firstGadgetSize k)
    P.g P.m₁ P.m₃ P.branchSize P.w P.finalScale := by
  exact {
    hr := rfl
    hh := h.h
    H0 := by simp [ParameterSet.Frame2]
    H1 := frame_height_eq_h_of_last_stage_le (by simp [ParameterSet.totalDepth, ParameterSet.i₁])
    H2 := frame_height_eq_h_of_last_stage_le (by unfold ParameterSet.r; omega)
    Hw := h.frame_height_lt_two_pow_w
    ok := h.construction_within_bounds hφ
    b1 := h.construction_index_capacity_bound φ
    b2 := lt_of_exponent_lt (Upper.mul Upper.eq_zero_of_zsmul_eq_zero h.scale2.D.up) (Lower.two_pow _) (by have := h.sc.kt; simplify_choice_constraints h)
    cells := h.H_succ_le_two_pow_b
    ten_pow_eight_le_T := h.ten_pow_eight_le_T
    b_le_T2 := h.b_le_T
    x1 := h.layout_cost_le_first_size ε ψ cn
    scaled_C_zero_add_beta_le_C_zero_aux := h.first_size_le_two_pow_T
    faces := le_of_bounds h.final_capital_S_upper_bound (h.layout_remainder_card_lower_bound ε ψ cn) (by omega)
    size := h.triple_form_cost_le_size_bound ε ψ cn
    hWidthLower2 := h.scaled_size_add_D_lt_two_pow_w
    combinedTensor := h.exists_endpoint_routing_check ε ψ cn
    hSizeLe10 := h.advice_cost_le_layout_capacity
    c1 := le_of_bounds (Upper.add h.h_div_D_upper_bound Upper.one2) h.scale2.c₁.lo (by simplify_choice_constraints h)
    g1 := h.layout_input_count_le_g ε ψ cn
    hRegular18 := h.scaled_first_cost_add_m_three_le_m_one
    heightCostBound := h.scaled_g_add_m_one_le_c
    hMThreeLower := h.combined_cm_cost_le_m_three
    hHLower := h.scaled_g_add_m_three_add_s_le_h
    acc := h.scaled_assignment_count_le_two_pow_s ε ψ cn
    auxiliary_structure_of_components := h.total_count_lt_two_pow_Delta ε ψ cn }

end AuxiliaryTheory.SignedSumProduct.Choice
