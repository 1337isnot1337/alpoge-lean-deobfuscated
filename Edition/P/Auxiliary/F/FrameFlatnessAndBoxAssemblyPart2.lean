/- Reading edition
Computes piecewise frame heights, proves flatness on three height regimes, records
elementary budget order facts, and combines growth and box hypotheses into box bounds for
combined consistency products.
-/

module
public import P.Auxiliary.P.ParameterChoiceExistencePart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open DecodeBudget

lemma nonempty_binary_prod_add_equiv (m l : ℕ) : Nonempty (BinaryVector m × BinaryVector l ≃+ BinaryVector (m + l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R := ZMod 2) _ _ (by simp)).toAddEquiv⟩

variable {k : ConstParams} {choiceData : AuxConstants} {P : ParameterSet}

private lemma frame_height_eq (j : ℕ) : (P.Frame2 k).H j =
    if j = 0 then P.h else if j < P.i₁ k then P.firstScale else if j < P.totalDepth k then P.secondScaleBound else P.h := rfl
private lemma one_le_first_end : 1 ≤ P.i₁ k := by unfold ParameterSet.i₁; omega
private lemma first_end_le_total_depth : P.i₁ k ≤ P.totalDepth k := by unfold ParameterSet.totalDepth; omega

lemma frame_flat_initial (h : AdmissibleConstructionParameters k choiceData P) : (P.Frame2 k).Flat 1 (1 + k.e * P.I₁) P.firstScale :=
  ⟨le_rfl, by rw [frame_height_eq, ite_eq_left rfl]; exact h.hH, fun j hj hj' => by
    rw [frame_height_eq, ite_eq_right (by omega), ite_eq_left (show j < P.i₁ k from hj')]⟩
lemma frame_flat_middle (h : AdmissibleConstructionParameters k choiceData P) : (P.Frame2 k).Flat (P.i₁ k) (P.totalDepth k) P.secondScaleBound := by
  have := one_le_first_end (k := k) (P := P)
  refine ⟨this, ?_, fun j hj hj' => ?_⟩
  · rcases Nat.eq_zero_or_pos (P.i₁ k - 1) with h0 | h0
    · rw [frame_height_eq, ite_eq_left h0]; exact h.hH.trans h.HH
    · rw [frame_height_eq, ite_eq_right (by omega), ite_eq_left (by omega)]; exact h.HH
  · rw [frame_height_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj']
lemma frame_flat_final (r) : (P.Frame2 k).Flat (P.totalDepth k + 1) r P.h := by
  have := one_le_first_end (k := k) (P := P); have := first_end_le_total_depth (k := k) (P := P)
  refine ⟨by omega, le_of_eq ?_, fun j hj hj' => ?_⟩ <;>
    rw [frame_height_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma BoxBudget.le_refl3 (p : BoxBudget) : p.Le p := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
private lemma BoxBudget.zero_add_le (p : BoxBudget) : BoxBudget.Le (⟨0, 0, 0, 0, 0⟩ + p) p :=
  ⟨(zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le⟩
private lemma BoxBudget.zero_add_depth (p : BoxBudget) : (⟨0, 0, 0, 0, 0⟩ + p : BoxBudget).span = p.span := zero_add _

lemma box_of_final_interval_bounds (h : AdmissibleConstructionParameters k choiceData P) (X : HasUniformLogStageBound choiceData.x choiceData.C choiceData.C₂) (Y : HasUniformBoxBound choiceData.e' choiceData.x choiceData.C choiceData.C₃) (hK : 0 < choiceData.K) {φ}
    (hφ : UniformFourVertexRepresentation (choiceData.x + 1) choiceData.K P.C₀ P.C₀' choiceData.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.BlockIndex * card (P.FirstSlots k) + (P.π + (P.baseScale2 + (P.firstRadius * 2 + P.layoutScale)))) (h2 : card J₂ ≤ P.W₀ + P.sizeFactor)
    (h3 : card Kv ≤ P.secondVolume k) (i) (hi : P.totalDepth k + 1 ≤ i) (hr : i + (P.boxFinset k choiceData).span ≤ P.r k choiceData) :
    @Box _ _ (P.combinedValue k choiceData φ) (P.Frame2 k) P.h i (P.boxFinset k choiceData) _ (both
      (globalFlaggedConsistency (T := P.T) (J := J₁) (CodeBit := Fin P.T ⊕ Fin P.T) (Kv := BinaryVector (P.l + 1)))
      (both (globalFlaggedConsistency (J := J₂) (CodeBit := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (deductionProduct (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.levelStepCount))) (CodeBit := Fin (P.levelStepCount - 2)) (Kv := Fin 2)))) := by
  let _ : Val := P.combinedValue k choiceData φ
  have env : FrameSetup (P.combinedValue k choiceData φ) (P.Frame2 k) choiceData.x choiceData.C P.T P.h (P.totalDepth k + 1) (P.r k choiceData) P.v₀ choiceData.K P.n :=
    ⟨frame_flat_final _, h.Delta_le_v_zero_mul_two_pow_T, h.ten_pow_eight_le_T, h.n_pos, h.n_le_T, hK, P.C₀, P.C₀', choiceData.β, φ, hφ,
      fun j h1 h2 => (Val.block_has h1 h2).mono Val.le_sum_left, h.scaled_h_le_C_zero_mul_capacity, h.scaled_C_sq_le_C_zero, h.scaled_C_sq_bound_le_C_zero_aux, h.constant_sum_mul_n_le_D⟩
  have e0 : (P.stageCost choiceData (2 ^ (P.l + 1))).span = 3 * P.logT := rfl
  have e1 : (P.stageCost choiceData (P.secondVolume k)).span = 3 * P.logT := rfl
  have hFinalEqLam : (P.finalCost choiceData).span = P.lam := rfl
  have e2 : (P.stageCost choiceData (P.secondVolume k) + P.finalCost choiceData).span = 3 * P.logT + P.lam := rfl
  have hNestedLogTEq : (P.boxFinset k choiceData).span = 3 * P.logT + (3 * P.logT + P.lam) := rfl
  have hF := frame_flat_final (k := k) (P := P) (P.r k choiceData)
  have hAtIndex := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) (2 ^ (P.l + 1)) P.v P.logT hi (by omega) rfl h.triple_T_pow_le_two_pow_l_succ h.scaled_index_count_le_v h.three_quarter_pow_mul_l_capacity_le_v h.C_two_mul_v_zero_le_v
    h.C_two_mul_v_le_two_pow_T J₁ (Fin P.T ⊕ Fin P.T) (BinaryVector (P.l + 1)) h1 (by simp) (by simp)
  have hAtShiftedIndex := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.logT + 0)) (P.W₀ + P.sizeFactor) (P.T + P.T) (P.secondVolume k) P.v P.logT (by omega)
    (by omega) rfl h.triple_T_pow_le_combined_count h.ambient_mul_combined_count_le_v h.three_quarter_pow_mul_count_le_v h.C_two_mul_v_zero_le_v h.C_two_mul_v_le_two_pow_T J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have hFinalStep := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.logT + 0) + (3 * P.logT + 0)) P.W₃ P.levelStepCount P.kt P.z P.lam P.v (by omega)
    (by omega) h.encoding_length_le_T h.encoding_length_sq_le_z_pow h.C_three_le_z h.log_T_add_two_pow_le_lam h.scaled_n_add_log_sq_le_kt h.W_three_encoding_cost_le_v h.half_T_encoding_cost_le_v h.C_three_mul_v_zero_le_v h.z_sq_mul_lam_mul_v_le_two_pow_T (Fin P.W₃) (Fin (2 ^ (2 * P.levelStepCount)))
    (Fin (P.levelStepCount - 2)) (Fin 2) (by simp) (by simp) (by have := h.two_le_encoding_length; simp; omega)
  have hIsSign : ∀ {J CodeBit Kv : Type} (x : BinaryVector P.T → J × ((Bool ⊕ CodeBit) ⊕ Kv) → F), IsSign (globalFlaggedConsistency x) := fun _ => IsSign.indicator2 _
  have hIsSignTransform : ∀ x, IsSign (deductionProduct (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.levelStepCount))) (CodeBit := Fin (P.levelStepCount - 2))
    (Kv := Fin 2) x) := fun _ => IsSign.abelianProd fun _ => IsSign.abelianProd fun _ => IsSign.indicator2 _
  exact Box.both hAtIndex (Box.both hAtShiftedIndex hFinalStep hIsSign hIsSignTransform (hF.sub2 (by omega) (by omega) (by omega))) hIsSign
    (fun x => (hIsSign _).mul (hIsSignTransform _)) (hF.sub2 hi (by omega) (by omega))

lemma gradedFamily (h : AdmissibleConstructionParameters k choiceData P) (L : recursiveStep k.a k.e k.K k.n₀) (X : HasUniformLogStageBound choiceData.x choiceData.C choiceData.C₂) (Y : HasUniformBoxBound choiceData.e' choiceData.x choiceData.C choiceData.C₃)
    (hK : 0 < choiceData.K) {φ} (hφ : UniformFourVertexRepresentation (choiceData.x + 1) choiceData.K P.C₀ P.C₀' choiceData.β P.n φ) {V₁ : Val} {E : (P.FirstLayer k → F) → LaurentPoly}
    (v1 : V₁.withinBounds P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.Index7 ≤ 2 * (k.e * P.I₁))
    (hE : @hasSizeBound V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @IntermediateBoxBound (P.combinedValue k choiceData φ) (P.Frame2 k) (P.toLayout k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.totalDepth k + 1) (P.r k choiceData) (P.p k choiceData) := by
  have hj : (j : ℕ) * P.k₁ k + P.k₁ k ≤ (P.H + 1) * P.k₁ k := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt
  have hIndexBound : 1 + k.e * P.I₁ + j * P.k₁ k + P.k₁ k ≤ P.totalDepth k := by simp only [ParameterSet.totalDepth, ParameterSet.i₁]; omega
  have hk₁ : P.k₁ k = k.e * P.I₂ + 1 := rfl
  obtain ⟨ε₂⟩ := nonempty_binary_prod_add_equiv P.T₂ P.l₂
  obtain ⟨-, E', -, -, -, hEPrimeFst, hEPrimeSnd, -, hS⟩ := L V₁ P.D₁ (1 + k.e * P.I₁ + j * P.k₁ k) P.l₂ P.I₂ P.RoutingDataIndex P.thirdScaleBound P.secondaryScale
    (k.a * P.I₂ + 1) P.γ₂ P.alphaBound (v1.mono le_rfl le_rfl (by omega)) h.one_le_I_two (by rw [v2]; exact h.alpha_add_three_le_two_pow_I_two) h.one_le_second_constant h.scaled_second_constant_le_aux h.second_cubic_bound_le_block_size
    h.second_block_size_dvd_two_pow_l_two h.scaled_block_size_le_two_pow_l_two h.second_scaled_block_le_D_one h.one_le_gamma_two h.gamma_two_le_two_pow_I_two le_rfl (by
      rw [card_relations, v2]; have := h.second_offset_lt_two_pow_second_width; have := Nat.mul_le_mul_right (4 * 4 ^ P.α k) v3; omega)
  have hS' := hS P.T₂ (P.T₂ + P.l₂) (P.y₂ k) (P.n₂ k) P.σ₃ ε₂ (P.FirstLayer k)
    ⟨P.Frame2 k, P.secondScaleBound, 1 + k.e * P.I₁ + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩ P.sideBound h.one_le_y_two h.combined_index_card_le_y_two
    (by rw [v2]; rfl) (by rw [v2]; exact h.scaled_y_two_le_two_pow_T_two) h.scaled_sigma_three_le_n_two h.D1 rfl
    ((frame_flat_middle h).sub2 (by simp only [ParameterSet.i₁]; omega) (by omega) (by omega)) h.second_scale_cost_le_second_height h.second_admissible_scale h.second_combined_count_bound h.second_scaled_n_two_bound
    (fun x => ∏ g, E (x g)) (@TranslatedRepresentationLaws.loc V₁ (@local_rules V₁) _ _ _ _ hE)
  clear hS
  revert E'
  rw [v2]
  intro E' hEPrimeFst hEPrimeSnd hS'
  let e : BinaryVector (P.T₂ + P.l₂) × P.FirstLayer k ≃ (P.FirstLayer k × BinaryVector P.T₂) × BinaryVector P.l₂ :=
    { toFun := fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2)
      invFun := fun q => (ε₂ (q.1.2, q.2), q.1.1)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have hX : card (BinaryVector (P.T₂ + P.l₂) × P.FirstLayer k) = P.firstLayerVolume k := by simp [ParameterSet.firstLayerVolume]
  have hN := signed_expansion_of_tagged_network (Λ := P.Λ) e (f := fun x : BinaryVector (P.T₂ + P.l₂) × P.FirstLayer k → F => ∏ g, E fun q => x (g, q)) hS'
    (fun b => by rw [hX]; exact h.class_counts_le_two_pow_Lambda b) h.scaled_n_two_lt_two_pow_Lambda h.q_two_le_two_pow_Lambda
  let _ : Val := P.combinedValue k choiceData φ
  have hR := frame_bound_of_signed_expansion (T := P.T) (sizeFactor := P.sizeFactor) (x := P.x₂) (Q := Fin P.W₀) hN hEPrimeFst h.ten_pow_eight_le_T (by simp) h.scaled_sigma_two_le_sigma_three_mul
    (by simpa using h.ambient_cost_le_x_two) h.x_two_le_two_pow_T (by simpa [ParameterSet.secondScale] using h.W_zero_mul_scaled_n_two_le_two_pow_T)
  have hRMono := hR.mono (c' := P.c + (P.firstCost k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T) (by have := h.c_add_scaled_cost_le_c_two; simp only [add_zero, zero_mul]; omega) rfl
    (q := P.p₂ k) (by simp only [Fintype.card_fin, hX]; exact BoxBudget.le_refl3 _)
  have hSumCard : card (Fin P.W₀ × Fin (P.sideBound false) ⊕ Fin P.sizeFactor × Fin (P.sideBound true)) = P.blockCost := by simp [ParameterSet.blockCost, ParameterSet.sideBound]
  have hs : (P.Frame2 k).s = P.s := rfl
  have hCmZero : (P.p₂ k).cm = 0 := rfl
  have hFrameAtOffset := extend_by_keyed_lookup (V := P.combinedValue k choiceData φ) (Frame2 := P.Frame2 k) (T := P.T) (i := 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂)
    (c := P.c + (P.firstCost k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T + ((P.p₂ k).S + (P.p₂ k).cm) * 2 ^ P.T)
    (h := P.secondScaleBound) (D₁ := P.D₁) (m := P.secondGadgetSize k) (d := P.d) (k := P.levelStepCount) (W := P.W₃)
    (J := Fin P.W₀ × Fin (P.sideBound false) ⊕ Fin P.sizeFactor × Fin (P.sideBound true)) (E := E')
    hEPrimeSnd h.D_one_pos h.d1 h.d2 (fun j' hj' => (Val.block_has (Nat.zero_le _) (by omega)).mono Val.le_sum_right)
    (by
      show card (P.SecondLayer k) + (1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1) * (P.d + 1) + 3 ≤ P.levelStepCount
      have := h.d3
      have := Nat.mul_le_mul_right (P.d + 1) (show 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1 ≤ P.totalDepth k + 1 by omega)
      omega)
    (by rw [hSumCard]; exact h.twice_combined_width_bound) ((frame_flat_middle h).sub2 (by simp only [ParameterSet.i₁]; omega) (by omega) (by omega))
    (by have := h.combined_cost_le_second_height; rw [hSumCard, hs, hCmZero]; simp only [add_zero, zero_add, zero_mul, add_mul] at *; omega)
  have hBoth := (hFrameAtOffset.mono le_rfl rfl (q := P.p₃) (by rw [hSumCard]; exact BoxBudget.le_refl3 _)).both
    (k := globalFlaggedConsistency (T := P.T) (J := Fin P.W₀ ⊕ Fin P.sizeFactor) (CodeBit := Fin P.T ⊕ Fin P.T)
      (Kv := Fin (P.secondScale k) ⊕ (BinaryVector (P.T₂ + P.l₂) × P.FirstLayer k))) (fun _ => IsSign.indicator2 _)
  have hMono := ((FrameReduction.of_dist_le2 (product_reduction_zero_cost (T := P.T) (Q := Fin P.W₀) (t := P.T₂ + P.l₂) E)).trans (hRMono.trans hBoth)).mono
    le_rfl (BoxBudget.zero_add_depth _) (BoxBudget.zero_add_le _)
  have hP : FrameReduction (P.Frame2 k) (1 + k.e * P.I₁ + j * P.k₁ k) P.c (P.pre k) _ _ := (FrameReduction.of_dist_le2 (reduce_to_global_consistency (P.toLayout k ε ψ cn) (prodGates E))).trans (hMono.both (k := globalFlaggedConsistency) (fun _ => IsSign.indicator2 _))
  have hpe : (P.pre k).span = P.k₁ k := by show 0 + (k.e * P.I₂ + 1) = _; omega
  have c1 : card (P.toLayout k ε ψ cn).PortIndex ≤ card P.BlockIndex * card (P.FirstSlots k) + (P.π + (P.baseScale2 + (P.firstRadius * 2 + P.layoutScale))) := by simp
  have hCardLe : card (Fin (P.secondScale k) ⊕ (BinaryVector (P.T₂ + P.l₂) × P.FirstLayer k)) ≤ P.secondVolume k := by
    rw [Fintype.card_sum, hX, Fintype.card_fin]; rfl
  have key := intermediate_box_of_reduction (h := P.h) (r := P.r k choiceData) (i₂ := P.totalDepth k + 1) (q := P.boxFinset k choiceData) hP
    (fun _ => (IsSign.indicator2 _).mul ((IsSign.indicator2 _).mul (IsSign.abelianProd fun _ => IsSign.abelianProd fun _ => IsSign.indicator2 _)))
    (by rw [hpe]; omega) (fun i hi hr => box_of_final_interval_bounds h X Y hK hφ c1 (by simp) hCardLe i hi hr)
  rw [hpe] at key
  exact key

end
end AuxiliaryTheory.SignedSumProduct
