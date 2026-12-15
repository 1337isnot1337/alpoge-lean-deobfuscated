/- Reading edition
Combines local fixed point checks, routing tests, and cardinality estimates to bound the
representation size and advice needed to verify layered wiring outputs.
-/

module
public import P.Auxiliary.A.AssembledSourceCodesForLayout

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
  have hA : ∀ i, DependsOnOneCoord fun z : ι ⊕ Fin 2 → F => a (fun j => z (.inl j)) i := fun i => (ha i).reindex2 Sum.inl
  have hB : ∀ i, DependsOnOneCoord fun z : ι ⊕ Fin 2 → F => b (fun j => z (.inl j)) i := fun i => (hb i).reindex2 Sum.inl
  have c1 := Carry2.binary_lt_with_carry n hA hB ((Comp.DependsOnOneCoord.coord3 (.inr 0)).map fun _ => 0) (Comp.DependsOnOneCoord.coord3 (.inr 0))
  have c2 := Carry2.binary_lt_with_carry n hA hB (hWitness.reindex2 Sum.inl) (Comp.DependsOnOneCoord.coord3 (.inr 1))
  have hCoordPair := atom_relation (Comp.DependsOnOneCoord.coord3 (.inr 0 : ι ⊕ Fin 2)) (Comp.DependsOnOneCoord.coord3 (.inr 1)) (ho.reindex2 Sum.inl)
    fun e₁ e₂ o => (o = 1 ↔ e₁ ≠ 1 ∧ e₂ = 1)
  have := elim_unique_witness (q := fun x => o x = indicator2 (v x = 1 ∧ a x = b x)) (indicator_and (indicator_and c1 c2) hCoordPair)
    (fun x => ![indicator2 (binaryEncode (a x) < binaryEncode (b x)), indicator2 (binaryEncode (a x) < binaryEncode (b x) ∨ binaryEncode (a x) = binaryEncode (b x) ∧ v x = 1)]) (by
      intro x e
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [funext_iff, Fin.forall_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [eq_indicator_iff_one_iff, eq_indicator_iff_one_iff, eq_indicator_iff_one_iff, ← binaryEncode_injective.eq_iff]
      have hZeroNeOne : ¬ (0 : F) = 1 := zero_ne_one
      generalize binaryEncode (a x) = A, binaryEncode (b x) = B, v x = V, o x = O, e 0 = E₀, e 1 = E₁
      rcases lt_trichotomy A B with h | h | h
      · have h' : A ≠ B := h.ne
        tauto
      · have h' : ¬ A < B := by omega
        tauto
      · have h' : ¬ A < B := by omega
        have h'' : A ≠ B := by omega
        tauto)
  exact of_size_le this (by simp; omega)

namespace LayeredLayout
variable (𝓛 : LayeredLayout)
abbrev LayoutOutputIndex := Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.GateVarIndex ⊕ 𝓛.Cell2 × Fin 𝓛.b ⊕ Fin 𝓛.firstRadius
abbrev ConsistentWithZero := ((𝓛.LayoutOutputIndex ⊕ Option 𝓛.RawRecordIndex) ⊕ 𝓛.CellCodeIndex) ⊕ Fin 𝓛.T

def LayoutOutputsConsistent (y : 𝓛.LayoutOutputIndex → F) (ok : F) (rw : 𝓛.RawRecordIndex → F) (ar : 𝓛.CellCodeIndex → F) (ad : BinaryVector 𝓛.T) : Prop :=
  ok = 1 ∧ (∀ c k, y (.inr (.inl (c, k))) =
      𝓛.stageRecordUpdate c rw (𝓛.assembledSourceCode c rw ad ar) (fun k => y (.inr (.inl (c, k)))) k) ∧
    (∀ q t, y (.inr (.inr (.inl (q, t)))) = rw (.inr (.inl q, some t))) ∧
    ∀ r, y (.inr (.inr (.inr r))) = rw (.inr (.inr (.inl (r, false)), none))
def routingTestInput (rw : 𝓛.RawRecordIndex → F) (ar : 𝓛.CellCodeIndex → F) (ad : BinaryVector 𝓛.T) :
    𝓛.Cell2 × Fin 𝓛.b ⊕ (𝓛.Cell2 ⊕ 𝓛.Cell2 ⊕ Fin 𝓛.baseScale2) × 𝓛.SourceCodeIndex → F :=
  Sum.elim (fun k => rw (.inr (.inl k.1, some k.2))) fun k =>
    k.1.elim (fun q => 𝓛.slotSourceCode rw ad (.inl q) k.2) fun a => ar (a, k.2)

section
variable {𝓛} {ι : Type} [Nonempty ι] {y : (ι → F) → 𝓛.LayoutOutputIndex → F} {ok : (ι → F) → F} {rw : (ι → F) → 𝓛.RawRecordIndex → F}
  {ar : (ι → F) → 𝓛.CellCodeIndex → F} {ad : (ι → F) → BinaryVector 𝓛.T}

lemma row_entry_depends_on_one_coord (hrw : ∀ k, DependsOnOneCoord (rw · k)) (hAdDepends : ∀ k, DependsOnOneCoord (ad · k)) (u k) :
    DependsOnOneCoord fun x => 𝓛.slotSourceCode (rw x) (ad x) u k := by
  rcases k with o | t | t
  · exact hrw _
  · exact hAdDepends _
  · exact Comp.DependsOnOneCoord.const (ι := ι) (𝓛.cn u t)
lemma stage_input_depends_on_one_coord (hrw : ∀ k, DependsOnOneCoord (rw · k)) (hArDepends : ∀ k, DependsOnOneCoord (ar · k)) (hAdDepends : ∀ k, DependsOnOneCoord (ad · k)) (c i k) :
    DependsOnOneCoord fun x => 𝓛.assembledSourceCode c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | k
    · exact hrw _
    · exact Comp.DependsOnOneCoord.const (ι := ι) (binaryDecode 𝓛.b c t)
    · exact hrw _
  · exact hArDepends _
  · exact hArDepends _
  · exact row_entry_depends_on_one_coord hrw hAdDepends _ _
lemma routing_input_depends_on_one_coord (hrw : ∀ k, DependsOnOneCoord (rw · k)) (hArDepends : ∀ k, DependsOnOneCoord (ar · k)) (hAdDepends : ∀ k, DependsOnOneCoord (ad · k)) (k) :
    DependsOnOneCoord fun x => 𝓛.routingTestInput (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  · exact hrw _
  · exact row_entry_depends_on_one_coord hrw hAdDepends _ _
  · exact hArDepends _

lemma auxiliary_stage_fixed_point_entry (c) {d : (ι → F) → 𝓛.PortIndex → 𝓛.SourceCodeIndex → F} {z : (ι → F) → 𝓛.GateVarIndex → F} (hrw : ∀ k, DependsOnOneCoord (rw · k))
    (hd : ∀ i k, DependsOnOneCoord (d · i k)) (hz : ∀ k, DependsOnOneCoord (z · k)) (k) :
    hasSizeBound (10 * 𝓛.b + 5) fun x => indicator2 (z x k = 𝓛.stageRecordUpdate c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, a | t⟩
  · exact of_size_le (atom_relation (hz _) (hrw _) (hz (.inl k)) fun u w _ => u = w) (by omega)
  · cases a
    · exact of_size_le (atom_relation (hz _) (hz (.inr (i, .inl true))) (hz (.inr (i, .inl true)))
        fun u w _ => u = (indicator2 (i.isLeft = true) : F) * w) (by omega)
    · exact auxiliary_gated_vector_equality (a := fun x t => d x i (.inl (some t))) (b := fun _ => binaryDecode 𝓛.b c)
        (fun t => hd i _) (fun t => Comp.DependsOnOneCoord.const (ι := ι) _) (hd i _) (hz _)
  · exact of_size_le (atom_relation (hz _) (hz (.inr (i, .inl true))) (hd i (.inr t)) fun u w r => u = w * r) (by omega)

lemma auxiliary_layout_consistency (hy : ∀ k, DependsOnOneCoord (y · k)) (hOkDepends : DependsOnOneCoord ok) (hrw : ∀ k, DependsOnOneCoord (rw · k)) (hArDepends : ∀ k, DependsOnOneCoord (ar · k))
    (hAdDepends : ∀ k, DependsOnOneCoord (ad · k)) :
    hasSizeBound (1 + ((𝓛.H + 1) * (card 𝓛.GateVarIndex * (10 * 𝓛.b + 5)) + (card 𝓛.Cell2 * 𝓛.b + 𝓛.firstRadius)))
      fun x => indicator2 (𝓛.LayoutOutputsConsistent (y x) (ok x) (rw x) (ar x) (ad x)) := by
  refine of_size_le (indicator_and (atom_relation hOkDepends hOkDepends hOkDepends fun u _ _ => u = 1) (indicator_and
    (indicator_forall fun c => indicator_forall fun k => auxiliary_stage_fixed_point_entry c (d := fun x => 𝓛.assembledSourceCode c (rw x) (ad x) (ar x))
      (z := fun x k => y x (.inr (.inl (c, k)))) hrw (fun i k => stage_input_depends_on_one_coord hrw hArDepends hAdDepends c i k) (fun _ => hy _) k)
    (indicator_and (indicator_forall fun q => indicator_forall fun t => atom_relation (hy _) (hrw _) hOkDepends fun u w _ => u = w)
      (indicator_forall fun r => atom_relation (hy _) (hrw _) hOkDepends fun u w _ => u = w)))) ?_
  simp
end
end LayeredLayout

namespace Wiring
variable {𝓛 : LayeredLayout} {p : Wiring 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.withinBounds)
include hb ok

lemma layout_consistency_iff_outputs (hψ : 𝓛.IsGoodHash) (g : BinaryVector 𝓛.T) (y : 𝓛.LayoutOutputIndex → F) :
    𝓛.LayoutOutputsConsistent y 1 (p.wiringCode g) (p.pushforwardCellCode g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.layerGateVars c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.change_support_weight_bound (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = indicator2 (p.layerOf (g, .inr (.inl (r, false))) ≠ none) := by
  have ht : ∀ r, p.wiringCode g (.inr (.inr (.inl (r, false)), none)) = indicator2 (p.layerOf (g, .inr (.inl (r, false))) ≠ none) := by
    intro r
    simp only [Wiring.wiringCode, Sum.elim_inr]
    cases p.layerOf (g, .inr (.inl (r, false))) <;> simp [indicator2]
  simp only [LayeredLayout.LayoutOutputsConsistent, true_and, raw_record_stage_bit ok, ht]
  exact and_congr_left' (forall_congr' fun c => p.fixed_point_iff_stage_record (assembled_code_compatible hb ok hψ c g) _)

lemma routing_test_eq_array_indicator {Θ : (BinaryVector 𝓛.T → 𝓛.Cell2 × Fin 𝓛.b ⊕ (𝓛.Cell2 ⊕ 𝓛.Cell2 ⊕ Fin 𝓛.baseScale2) × 𝓛.SourceCodeIndex → F) → LaurentPoly}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : BinaryVector 𝓛.T × 𝓛.Cell2 | binaryEncode (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : BinaryVector 𝓛.T × 𝓛.Cell2, binaryEncode (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = indicator2 (∀ g p v, x g (.inr (.inr p, v)) = maskedPushforward (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : BinaryVector 𝓛.T → 𝓛.CellCodeIndex → F) : Θ (fun g => 𝓛.routingTestInput (p.wiringCode g) (ar g) g) = indicator2 (ar = p.pushforwardCellCode) := by
  have hk : ∀ (o : BinaryVector 𝓛.T × 𝓛.Cell2) t, 𝓛.routingTestInput (p.wiringCode o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.change_support_weight_bound o t :=
    fun o t => raw_record_stage_bit ok o.1 o.2 t
  rw [hΘ _ (fun γ => by simpa only [hk] using stage_fiber_card_le hb ok γ) (fun o => by simpa only [hk] using encoded_stage_lt hb ok o)]
  refine bool_indicator_congr ?_
  simp only [hk]
  constructor
  · intro h; funext g ⟨a, v⟩; exact h g a v
  · rintro rfl g a v; rfl
end Wiring

lemma LayeredLayout.row_index_card_le_stage_total (𝓛 : LayeredLayout) (h6 : 𝓛.b ≤ 𝓛.T) : card 𝓛.RawRecordIndex ≤ (𝓛.H + 1) * card 𝓛.GateVarIndex := by
  simp only [LayeredLayout.RawRecordIndex, LayeredLayout.GateVarIndex, LayeredLayout.PortIndex, LayeredLayout.SourceSlot, LayeredLayout.CodeBit, LayeredLayout.Cell2, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
  have : ((𝓛.H + 1) * 𝓛.π + 𝓛.firstRadius * 2 + 𝓛.layoutScale) * (𝓛.b + 1) ≤
      ((𝓛.H + 1) * (𝓛.π + 𝓛.baseScale2 + 𝓛.firstRadius * 2 + 𝓛.layoutScale)) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * card 𝓛.BlockIndex * card 𝓛.BoxRow)]
lemma LayeredLayout.extra_slots_le_stage_card (𝓛 : LayeredLayout) : 𝓛.baseScale2 + 𝓛.firstRadius ≤ card 𝓛.GateVarIndex := by
  simp only [LayeredLayout.GateVarIndex, LayeredLayout.PortIndex, LayeredLayout.CodeBit, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  nlinarith [Nat.zero_le (card 𝓛.BlockIndex * card 𝓛.WireIndex), Nat.zero_le (card 𝓛.BlockIndex * card 𝓛.BoxRow)]

lemma LayeredLayout.layout_consistency_cost_bounds {𝓛 : LayeredLayout} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (h6 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.GateVarIndex + 1) + (c + 1) * (card 𝓛.Cell2 + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.RawRecordIndex) < x ∧ card 𝓛.CellCodeIndex ≤ x ∧
      c * card 𝓛.Cell2 * (card 𝓛.SourceCodeIndex + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.GateVarIndex * (10 * 𝓛.b + 5)) + (card 𝓛.Cell2 * 𝓛.b + 𝓛.firstRadius)) ≤ x := by
  have hT : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow (by norm_num) _
  have key : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.GateVarIndex + 1) + (c + 1) * (card 𝓛.Cell2 + 1) →
      e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x := fun a e ha he => (Nat.mul_le_mul ha (he.trans hT)).trans h7
  have hR := 𝓛.row_index_card_le_stage_total h6
  have hB := 𝓛.extra_slots_le_stage_card
  have hCardLe : card 𝓛.SourceCodeIndex ≤ 4 * 𝓛.T := by
    simp only [LayeredLayout.SourceCodeIndex, LayeredLayout.CodeBit, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have hPowLe : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 := by
    have := Nat.pow_le_pow_left (show 𝓛.T + 1 ≤ 2 * 𝓛.T by omega) 4
    rw [mul_pow] at this; norm_num at this; exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key (𝓛.k₀ + (𝓛.H + 1) * card 𝓛.GateVarIndex + 2) 1 (by nlinarith) (by nlinarith)
    simp only [Fintype.card_fin, Fintype.card_option]; omega
  · rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact key _ _ (by nlinarith) (by nlinarith)
  · exact key _ _ (by nlinarith) (by nlinarith)
  · have := key ((𝓛.H + 1) * card 𝓛.GateVarIndex + card 𝓛.Cell2 + 1) (10 * 𝓛.b + 6) (by nlinarith) (by nlinarith)
    nlinarith

theorem parameterized_layout_output_test {𝓛 : LayeredLayout} {x c : ℕ} (hψ : 𝓛.IsGoodHash) (hn : 𝓛.HasRoutingCircuit c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (h6 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.GateVarIndex + 1) + (c + 1) * (card 𝓛.Cell2 + 1)) * 𝓛.T ^ 5 ≤ x)
    (hLabelCardLeEightSq : x ≤ 2 ^ 𝓛.T) : hasFamilySizeWithAdvice (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : WiringFamily 𝓛 x) (y : BinaryVector 𝓛.T → 𝓛.LayoutOutputIndex → F) =>
      indicator2 (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.exists_routing fun g k => y g (.inl k)).layerGateVars c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.exists_routing fun g k => y g (.inl k)).change_support_weight_bound (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          indicator2 ((P.exists_routing fun g k => y g (.inl k)).layerOf (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨Θ, hΘ, hIndexBound⟩ := hn 𝓛.SourceCodeIndex
  obtain ⟨s1, s2, hThreeIterates, hFrame⟩ := 𝓛.layout_consistency_cost_bounds h5 h6 h7
  have hl := hasFamilySizeWithAdvice.compare_of_coordinate_dependence (I := WiringFamily 𝓛 x) (T := 𝓛.T) (LayeredLayout.auxiliary_layout_consistency (ι := 𝓛.ConsistentWithZero)
    (y := fun z k => z (.inl (.inl (.inl k)))) (ok := fun z => z (.inl (.inl (.inr none))))
    (rw := fun z r => z (.inl (.inl (.inr (some r))))) (ar := fun z a => z (.inl (.inr a)))
    (ad := fun z t => z (.inr t)) (fun _ => Comp.DependsOnOneCoord.coord3 _) (Comp.DependsOnOneCoord.coord3 _) (fun _ => Comp.DependsOnOneCoord.coord3 _)
    (fun _ => Comp.DependsOnOneCoord.coord3 _) (fun _ => Comp.DependsOnOneCoord.coord3 _))
  have hp := (hasFamilySizeWithAdvice.of_dist_le2 (I := WiringFamily 𝓛 x) hΘ).comp
    (fun (z : 𝓛.ConsistentWithZero → F) k => 𝓛.routingTestInput (fun r => z (.inl (.inl (.inr (some r))))) (fun a => z (.inl (.inr a)))
      (fun t => z (.inr t)) k)
    (LayeredLayout.routing_input_depends_on_one_coord (fun _ => Comp.DependsOnOneCoord.coord3 _) (fun _ => Comp.DependsOnOneCoord.coord3 _) (fun _ => Comp.DependsOnOneCoord.coord3 _))
  have h4 := (((hl.mul hp).fix_advice fun _ g => g).sum2).subst_computed_inputs h5 (fun k : Fin 𝓛.k₀ => (.inl k : 𝓛.LayoutOutputIndex))
    (fun (P : WiringFamily 𝓛 x) κ p => indicator2 (P.good fun g k => κ (g, k)) * p.2.elim 1 ((P.exists_routing fun g k => κ (g, k)).wiringCode p.1))
    (fun P => P.fn) (by simpa using s1) hLabelCardLeEightSq
  refine hasFamilySizeWithAdvice.mono h4 ?_ ?_ ?_
  · have : 1 ≤ 𝓛.T ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · simp only [Fintype.card_fin, zero_add]
    have : 𝓛.T ≤ 𝓛.T ^ 2 := Nat.le_self_pow (by norm_num) _
    have : 1 ≤ x := by simp at s1; omega
    nlinarith
  · intro P y
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim]
    by_cases hg : P.good fun g k => y g (.inl k)
    · have hOkDepends := P.ok _ hg
      simp only [bool_indicator_of_true hg, one_mul, mul_one]
      rw [Finset.sum_congr rfl fun b _ => by rw [Wiring.routing_test_eq_array_indicator hb hOkDepends hIndexBound b, mul_comm], sum_indicator_eq_mul_right, prod_boolIndicator]
      exact bool_indicator_congr ⟨fun h => ⟨hg, fun g => (Wiring.layout_consistency_iff_outputs hb hOkDepends hψ g (y g)).1 (h g)⟩,
        fun h g => (Wiring.layout_consistency_iff_outputs hb hOkDepends hψ g (y g)).2 (h.2 g)⟩
    · simp only [bool_indicator_of_false hg, zero_mul]
      rw [bool_indicator_of_false fun h => hg h.1]
      refine Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ 0) ?_) _
      exact bool_indicator_of_false fun h => zero_ne_one h.1

end
end AuxiliaryTheory.SignedSumProduct
