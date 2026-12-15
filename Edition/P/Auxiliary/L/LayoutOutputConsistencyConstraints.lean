/- Reading edition
Combines local fixed-point checks with a routing test to verify layout outputs, encoded
labels and occupancy flags within explicit auxiliary and parameter budgets.
-/

module

public import P.Auxiliary.R.RoutedSourceCodeReconstruction

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2

lemma auxiliary_gated_vector_equality {ι : Type} {n : ℕ} {a b : (ι → F) → Fin n → F} {v o : (ι → F) → F} (ha : ∀ i, DependsOnOneCoord (a · i))
    (hb : ∀ i, DependsOnOneCoord (b · i)) (hWitness : DependsOnOneCoord v) (ho : DependsOnOneCoord o) :
    hasSizeBound (10 * n + 5) fun x => indicator2 (o x = indicator2 (v x = 1 ∧ a x = b x)) := by
  have w : ∀ t, DependsOnOneCoord fun x : ι ⊕ Bool → F => x (.inr t) := fun t => DependsOnOneCoord.coord3 _
  have cmp := fun {ci : (ι ⊕ Bool → F) → F} (h : DependsOnOneCoord ci) t => SignedSumProduct.Carry2.binary_lt_with_carry n (fun i => (ha i).reindex2 Sum.inl)
    (fun i => (hb i).reindex2 Sum.inl) h (w t)
  refine of_size_le (elim_unique_witness (indicator_and (indicator_and (cmp (DependsOnOneCoord.const 0) false) (cmp (hWitness.reindex2 Sum.inl) true))
    (atom_relation (ho.reindex2 Sum.inl) (w false) (w true) fun a b c => a = 1 ↔ b ≠ 1 ∧ c = 1))
    (fun x t => indicator2 (binaryEncode (a x) < binaryEncode (b x) ∨ binaryEncode (a x) = binaryEncode (b x) ∧ cond t (v x) 0 = 1)) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (f := u), Bool.forall_bool, cond, eq_indicator_iff_one_iff,
    ← binaryEncode_injective.eq_iff (a := a x)]
  refine and_congr_right fun h => ?_
  simp only [ne_eq, h.1, h.2]
  generalize binaryEncode (a x) = A, binaryEncode (b x) = B
  have : ¬ (0 : F) = 1 := zero_ne_one
  grind

namespace LayeredLayout
variable (𝓛 : LayeredLayout)
abbrev LayoutOutputIndex := Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.GateVarIndex ⊕ 𝓛.Cell2 × Fin 𝓛.b ⊕ Fin 𝓛.firstRadius
abbrev ConsistentWithZero := ((𝓛.LayoutOutputIndex ⊕ Option 𝓛.RawRecordIndex) ⊕ 𝓛.TensorWordExpansion) ⊕ Fin 𝓛.T

def LayoutOutputsConsistent (y : 𝓛.LayoutOutputIndex → F) (ok : F) (rw : 𝓛.RawRecordIndex → F) (ar : 𝓛.TensorWordExpansion → F) (ad : BinaryVector 𝓛.T) : Prop :=
  ok = 1 ∧ (∀ c k, y (.inr (.inl (c, k))) =
      𝓛.stageRecordUpdate c rw (𝓛.assembledSourceCode c rw ad ar) (fun k => y (.inr (.inl (c, k)))) k) ∧
    (∀ q t, y (.inr (.inr (.inl (q, t)))) = rw (.inr (.inl q, some t))) ∧
    ∀ r, y (.inr (.inr (.inr r))) = rw (.inr (.inr (.inl (r, false)), none))
def routingTestInput (rw : 𝓛.RawRecordIndex → F) (ar : 𝓛.TensorWordExpansion → F) (ad : BinaryVector 𝓛.T) :
    𝓛.Cell2 × Fin 𝓛.b ⊕ (𝓛.Cell2 ⊕ 𝓛.Cell2 ⊕ Fin 𝓛.inWidth) × 𝓛.SourceCodeIndex → F :=
  Sum.elim (fun k => rw (.inr (.inl k.1, some k.2))) fun k =>
    k.1.elim (fun q => 𝓛.slotSourceCode rw ad (.inl q) k.2) fun a => ar (a, k.2)

section
variable {𝓛} {ι : Type} [Nonempty ι] {y : (ι → F) → 𝓛.LayoutOutputIndex → F} {ok : (ι → F) → F} {rw : (ι → F) → 𝓛.RawRecordIndex → F}
  {ar : (ι → F) → 𝓛.TensorWordExpansion → F} {ad : (ι → F) → BinaryVector 𝓛.T}

lemma row_entry_depends_on_one_coord (hrw : ∀ k, DependsOnOneCoord (rw · k)) (hDep2 : ∀ k, DependsOnOneCoord (ad · k)) (u k) :
    DependsOnOneCoord fun x => 𝓛.slotSourceCode (rw x) (ad x) u k := by
  rcases k with o | t | t
  exacts [hrw _, hDep2 _, DependsOnOneCoord.const (𝓛.cn u t)]
lemma stage_input_depends_on_one_coord (hrw : ∀ k, DependsOnOneCoord (rw · k)) (har : ∀ k, DependsOnOneCoord (ar · k)) (hDep2 : ∀ k, DependsOnOneCoord (ad · k)) (c i k) :
    DependsOnOneCoord fun x => 𝓛.assembledSourceCode c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | t
    exacts [hrw _, DependsOnOneCoord.const _, hrw _]
  exacts [har _, har _, row_entry_depends_on_one_coord hrw hDep2 _ _]
lemma routing_input_depends_on_one_coord (hrw : ∀ k, DependsOnOneCoord (rw · k)) (har : ∀ k, DependsOnOneCoord (ar · k)) (hDep2 : ∀ k, DependsOnOneCoord (ad · k)) (k) :
    DependsOnOneCoord fun x => 𝓛.routingTestInput (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  exacts [hrw _, row_entry_depends_on_one_coord hrw hDep2 _ _, har _]

lemma auxiliary_stage_fixed_point_entry (c) {d : (ι → F) → 𝓛.PortIndex → 𝓛.SourceCodeIndex → F} {z : (ι → F) → 𝓛.GateVarIndex → F} (hrw : ∀ k, DependsOnOneCoord (rw · k))
    (hd : ∀ i k, DependsOnOneCoord (d · i k)) (hz : ∀ k, DependsOnOneCoord (z · k)) (k) :
    hasSizeBound (10 * 𝓛.b + 5) fun x => indicator2 (z x k = 𝓛.stageRecordUpdate c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, (_ | _) | t⟩
  · exact of_size_le (atom_relation (hz _) (hrw _) (hz (.inl k)) fun a b _ => a = b) (by omega)
  · exact of_size_le (atom_relation (hz _) (hz _) (hz (.inr (i, .inl true))) fun a b _ => a = indicator2 i.isLeft * b) (by omega)
  · exact auxiliary_gated_vector_equality (fun t => hd i (.inl (some t))) (fun t => DependsOnOneCoord.const (binaryDecode 𝓛.b c t)) (hd _ _) (hz _)
  · exact of_size_le (atom_relation (hz _) (hz _) (hd _ _) fun a b c => a = b * c) (by omega)

lemma auxiliary_layout_consistency (hy : ∀ k, DependsOnOneCoord (y · k)) (hValid : DependsOnOneCoord ok) (hrw : ∀ k, DependsOnOneCoord (rw · k)) (har : ∀ k, DependsOnOneCoord (ar · k))
    (hDep2 : ∀ k, DependsOnOneCoord (ad · k)) :
    hasSizeBound (1 + ((𝓛.H + 1) * (card 𝓛.GateVarIndex * (10 * 𝓛.b + 5)) + (card 𝓛.Cell2 * 𝓛.b + 𝓛.firstRadius)))
      fun x => indicator2 (𝓛.LayoutOutputsConsistent (y x) (ok x) (rw x) (ar x) (ad x)) :=
  of_size_le (indicator_and (atom_relation hValid hValid hValid fun a _ _ => a = 1) (indicator_and
    (indicator_forall fun c => indicator_forall fun k =>
      auxiliary_stage_fixed_point_entry c hrw (stage_input_depends_on_one_coord hrw har hDep2 c) (fun k => hy (.inr (.inl (c, k)))) k) (indicator_and
    (indicator_forall fun q => indicator_forall fun t => atom_relation (hy _) (hrw _) hValid fun a b _ => a = b)
    (indicator_forall fun r => atom_relation (hy _) (hrw _) hValid fun a b _ => a = b)))) (by simp)
end
end LayeredLayout

namespace Wiring
variable {𝓛 : LayeredLayout} {p : Wiring 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.withinBounds)
include hb ok

lemma layout_consistency_iff_outputs (hψ : 𝓛.IsGoodHash) (g : BinaryVector 𝓛.T) (y : 𝓛.LayoutOutputIndex → F) :
    𝓛.LayoutOutputsConsistent y 1 (p.diagonalPair g) (p.gridContraction2 g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.layerGateVars c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.change_support_weight_bound (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = indicator2 (p.layerOf (g, .inr (.inl (r, false))) ≠ none) := by
  have tag : ∀ u, p.diagonalPair g (.inr (u, none)) = indicator2 (p.layerOf (g, u) ≠ none) := fun u => by
    simp only [diagonalPair, Sum.elim_inr]
    rcases p.layerOf (g, u) with _ | c <;> simp
  simp only [LayeredLayout.LayoutOutputsConsistent, true_and, raw_record_stage_bit ok, tag]
  exact and_congr_left' (forall_congr' fun c => p.fixed_point_iff_stage_record (assembled_code_compatible hb ok hψ c g) fun k => y (.inr (.inl (c, k))))

lemma routing_test_eq_array_indicator {Θ : (BinaryVector 𝓛.T → 𝓛.Cell2 × Fin 𝓛.b ⊕ (𝓛.Cell2 ⊕ 𝓛.Cell2 ⊕ Fin 𝓛.inWidth) × 𝓛.SourceCodeIndex → F) → LaurentPoly}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : BinaryVector 𝓛.T × 𝓛.Cell2 | binaryEncode (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : BinaryVector 𝓛.T × 𝓛.Cell2, binaryEncode (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = indicator2 (∀ g p v, x g (.inr (.inr p, v)) = maskedPushforward (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : BinaryVector 𝓛.T → 𝓛.TensorWordExpansion → F) : Θ (fun g => 𝓛.routingTestInput (p.diagonalPair g) (ar g) g) = indicator2 (ar = p.gridContraction2) := by
  have key : ∀ (o : BinaryVector 𝓛.T × 𝓛.Cell2) t, 𝓛.routingTestInput (p.diagonalPair o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.change_support_weight_bound o t :=
    fun o t => raw_record_stage_bit ok ..
  rw [hΘ _ (by simpa only [key] using stage_fiber_card_le hb ok) (by simpa only [key] using encoded_stage_lt hb ok)]
  simp only [key, funext_iff, Prod.forall]
  rfl
end Wiring

lemma LayeredLayout.row_index_card_le_stage_total (𝓛 : LayeredLayout) (h6 : 𝓛.b ≤ 𝓛.T) : card 𝓛.RawRecordIndex ≤ (𝓛.H + 1) * card 𝓛.GateVarIndex := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  generalize card 𝓛.BlockIndex = w, card 𝓛.BoxOutputIndex = l, card 𝓛.BoxRow = s
  have a1 : ((𝓛.H + 1) * 𝓛.π + (𝓛.firstRadius * 2 + 𝓛.auxWidth)) * (𝓛.b + 1) ≤
      (𝓛.H + 1) * (𝓛.π + (𝓛.inWidth + (𝓛.firstRadius * 2 + 𝓛.auxWidth))) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith [Nat.zero_le (𝓛.H * (𝓛.inWidth + (𝓛.firstRadius * 2 + 𝓛.auxWidth)))]) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * w * s)]
lemma LayeredLayout.extra_slots_le_stage_card (𝓛 : LayeredLayout) : 𝓛.inWidth + 𝓛.firstRadius ≤ card 𝓛.GateVarIndex := by
  have : card 𝓛.PortIndex * 1 ≤ card 𝓛.PortIndex * card (Bool ⊕ 𝓛.CodeBit) := Nat.mul_le_mul_left _ Fintype.card_pos
  have : 𝓛.inWidth + 𝓛.firstRadius ≤ card 𝓛.PortIndex := by simp; omega
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.PortIndex]; omega

lemma LayeredLayout.layout_consistency_cost_bounds {𝓛 : LayeredLayout} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (h6 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.GateVarIndex + 1) + (c + 1) * (card 𝓛.Cell2 + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.RawRecordIndex) < x ∧ card 𝓛.TensorWordExpansion ≤ x ∧
      c * card 𝓛.Cell2 * (card 𝓛.SourceCodeIndex + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.GateVarIndex * (10 * 𝓛.b + 5)) + (card 𝓛.Cell2 * 𝓛.b + 𝓛.firstRadius)) ≤ x := by
  have raw := 𝓛.row_index_card_le_stage_total h6
  have busemannSlope : 𝓛.inWidth + 𝓛.firstRadius ≤ (𝓛.H + 1) * card 𝓛.GateVarIndex := 𝓛.extra_slots_le_stage_card.trans (Nat.le_mul_of_pos_left _ 𝓛.H.succ_pos)
  have rec' : card 𝓛.SourceCodeIndex ≤ 4 * 𝓛.T := by simp; omega
  have arr : card 𝓛.TensorWordExpansion = (card 𝓛.Cell2 + 𝓛.inWidth) * card 𝓛.SourceCodeIndex := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have hSucc : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 :=
    (Nat.pow_le_pow_left (by omega : _ ≤ 2 * 𝓛.T) 4).trans (by rw [mul_pow]; rfl)
  have p1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow four_ne_zero _
  have hAux12 : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by rw [pow_succ' _ 4]; exact Nat.mul_le_mul_right _ (by omega)
  have all : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * card 𝓛.GateVarIndex + c * card 𝓛.Cell2 + card 𝓛.Cell2 + 2 → e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x :=
    fun a e ha he => (Nat.mul_le_mul (ha.trans (by rw [mul_add, add_mul c, mul_add]; omega)) (he.trans hAux12)).trans h7
  rw [Fintype.card_fin, Fintype.card_option, arr, ← mul_assoc]
  refine ⟨(mul_one _).ge.trans (all _ _ (by omega) (by omega)), all _ _ (by omega) (by omega),
    all _ _ (by omega) (by omega), le_trans ?_ (all ((𝓛.H + 1) * card 𝓛.GateVarIndex + card 𝓛.Cell2 + 1) (10 * 𝓛.b + 6)
      (by omega) (by omega))⟩
  generalize (𝓛.H + 1) * card 𝓛.GateVarIndex = n, card 𝓛.Cell2 = w at *
  nlinarith [Nat.zero_le (w * 𝓛.b)]

theorem parameterized_layout_output_test {𝓛 : LayeredLayout} {x c : ℕ} (hψ : 𝓛.IsGoodHash) (hn : 𝓛.HasRoutingCircuit c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (h6 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.GateVarIndex + 1) + (c + 1) * (card 𝓛.Cell2 + 1)) * 𝓛.T ^ 5 ≤ x)
    (hAuxBound : x ≤ 2 ^ 𝓛.T) : hasFamilySizeWithAdvice (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : WiringFamily 𝓛 x) (y : BinaryVector 𝓛.T → 𝓛.LayoutOutputIndex → F) =>
      indicator2 (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.exists_routing fun g k => y g (.inl k)).layerGateVars c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.exists_routing fun g k => y g (.inl k)).change_support_weight_bound (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          indicator2 ((P.exists_routing fun g k => y g (.inl k)).layerOf (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨s1, s2, hSumEstimate3, hFrame6⟩ := LayeredLayout.layout_consistency_cost_bounds h5 h6 h7
  obtain ⟨Θ, hΘ, hEvalAeval⟩ := hn 𝓛.SourceCodeIndex
  have hrw : ∀ k, DependsOnOneCoord fun z : 𝓛.ConsistentWithZero → F => z (.inl (.inl (.inr (some k)))) := fun _ => DependsOnOneCoord.coord3 _
  have har : ∀ k, DependsOnOneCoord fun z : 𝓛.ConsistentWithZero → F => z (.inl (.inr k)) := fun _ => DependsOnOneCoord.coord3 _
  have hDep2 : ∀ k, DependsOnOneCoord fun z : 𝓛.ConsistentWithZero → F => z (.inr k) := fun _ => DependsOnOneCoord.coord3 _
  have loc := hasFamilySizeWithAdvice.compare_of_coordinate_dependence (T := 𝓛.T) (I := WiringFamily 𝓛 x) (of_size_le (LayeredLayout.auxiliary_layout_consistency (y := fun z k => z (.inl (.inl (.inl k))))
    (fun _ => DependsOnOneCoord.coord3 _) (DependsOnOneCoord.coord3 (.inl (.inl (.inr none)))) hrw har hDep2) hFrame6)
  have psi := (hasFamilySizeWithAdvice.of_dist_le2 (I := WiringFamily 𝓛 x) (local_rules.mono hΘ hSumEstimate3)).comp _ (LayeredLayout.routing_input_depends_on_one_coord hrw har hDep2)
  refine (hasFamilySizeWithAdvice.subst_computed_inputs h5 ((psi.mul loc).fix_advice fun _ g => g).sum2 Sum.inl _ (fun P => P.fn) s1 hAuxBound).mono ?_ ?_ fun P y => ?_
  · have : x * 1 ≤ x * 𝓛.T ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [mul_assoc]; omega
  · have : 1 * 𝓛.T ≤ x * 𝓛.T ^ 2 := Nat.mul_le_mul (by omega) (Nat.le_self_pow two_ne_zero _)
    rw [mul_assoc, Fintype.card_fin]; omega
  simp only [Sum.elim_inl, Sum.elim_inr, prod_boolIndicator, Option.elim]
  by_cases hg : P.good fun g k => y g (.inl k)
  · simp only [hg, boolIndicator_true, one_mul, Wiring.routing_test_eq_array_indicator hb (P.ok _ hg) hEvalAeval, sum_indicator_eq_mul_right, Wiring.layout_consistency_iff_outputs hb (P.ok _ hg) hψ,
      true_and]
  · simp only [hg, boolIndicator_false, zero_mul, false_and]
    exact sum_eq_zero fun ar _ => by rw [boolIndicator_of_false fun h => zero_ne_one (h 0).1, mul_zero]

end
end AuxiliaryTheory.SignedSumProduct
