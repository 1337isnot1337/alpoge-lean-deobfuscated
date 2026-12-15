/- Reading edition
Places vertices uniquely into dyadic blocks under a weighted capacity bound, tracks output
occurrences, and identifies the product over gates with the product of vertex sums.
-/

module

public import P.Auxiliary.S.ShiftedBaseEncodingOfSaturatedSums
public import P.Auxiliary.D.DyadicClassPlacementByRank

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DyadicPortRouting
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a bitCount : ℕ} {𝓜 : BaseFamily l} (e : ∀ k, 𝓜.RelationInput k ↪ Fin (a + 1)) (cd : 𝓜.squareCoords → Fin bitCount → F)
variable {X Λ C T GateIndex : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype GateIndex] {J M : ℕ} (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → LatticeExpression l) → LaurentPoly)

abbrev RulePiece (GateIndex : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := GateIndex × Fin (2 ^ (M - j))
def activePort (v : X) : Bool → C ⊕ Λ → Prop := act2 (st v) (op v)
def blockVertex (j : GateIndex) (p : DyadicBlock J M) : Option X := vertexAtPlace γ (activePort st op) (RulePiece GateIndex J M) ⟨p.1, j, p.2⟩
def blockOutput (j : GateIndex) (s : DyadicOutputIndex J M) : Option T :=
  (blockVertex γ st op j s.1).bind fun v => (selectByRank (activePort st op v true) s.2).bind (portOutput (st v))
def initialLabelBit (cl : Option Λ ↪ (Fin J → F)) (j : GateIndex) (y : TaggedExpansionIndex J M γ bitCount l (a + 1)) : F :=
  (blockVertex γ st op j y.1).elim 0 fun v => (selectByRank (activePort st op v y.2.1) y.2.2.1).elim 0 (portEncoding e cd (st v) (op v) cl) y.2.2.2
def UniqueBlockPlacement (GateIndex : Type) [Fintype GateIndex] (J M : ℕ) : Prop := ∀ v, ∃! p : GateIndex × DyadicBlock J M, blockVertex γ st op p.1 p.2 = some v

variable {γ st op}

lemma card_level_place_mul_pow (h : J ≤ M) (j : Fin (J + 1)) : card (RulePiece GateIndex J M j) * 2 ^ j.1 = card GateIndex * 2 ^ M := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

lemma unique_block_placement_of_capacity (hγ : 1 ≤ γ) (hM : J ≤ M) (h1 : card (C ⊕ Λ) ≤ 2 ^ J)
    (h : 2 * ∑ v, (γ * (1 + dist_sq_le_of_segment (activePort st op v true)) + dist_sq_le_of_segment (activePort st op v false)) ≤ card GateIndex * (2 ^ M * γ)) :
    UniqueBlockPlacement γ st op GateIndex J M := fun v => by
  obtain ⟨⟨c, j, p⟩, hp, hu⟩ := exists_unique_vertex_place (Pl := RulePiece GateIndex J M) hγ h1
    (fun j => by rwa [← mul_assoc, card_level_place_mul_pow hM, mul_assoc]) v
  exact ⟨(j, ⟨c, p⟩), hp, fun ⟨j', c', p'⟩ h => by cases hu ⟨c', j', p'⟩ h; rfl⟩

lemma active_count_le_of_block_vertex {j : GateIndex} {p : DyadicBlock J M} {v : X} (h : blockVertex γ st op j p = some v) (b : Bool) :
    dist_sq_le_of_segment (activePort st op v b) ≤ 2 ^ p.1.1 * cond b 1 γ := active_count_le_of_vertex_at_place h b

lemma block_output_eq_some_iff {j : GateIndex} {s : DyadicOutputIndex J M} {t : T} : blockOutput γ st op j s = some t ↔ ∃ v i, blockVertex γ st op j s.1 = some v ∧
    selectByRank (activePort st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [blockOutput, Option.bind_eq_some_iff, portOutput, Option.join_eq_some_iff]

lemma output_slot_unique_of_vertex_port (h : UniqueBlockPlacement γ st op GateIndex J M) {s s' : GateIndex × DyadicOutputIndex J M} {v : X} {i : C ⊕ Λ}
    (c : blockVertex γ st op s.1 s.2.1 = some v) (d : selectByRank (activePort st op v true) s.2.2 = some i)
    (c' : blockVertex γ st op s'.1 s'.2.1 = some v) (d' : selectByRank (activePort st op v true) s'.2.2 = some i) : s = s' := by
  obtain ⟨j, p, s⟩ := s
  obtain ⟨j', p', s'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  rw [show s = s' from Fin.ext (select_by_rank_unique_index d d')]

lemma exists_block_output_iff (h : UniqueBlockPlacement γ st op GateIndex J M) (t : T) :
    (∃ (j : GateIndex) (s : DyadicOutputIndex J M), blockOutput γ st op j s = some t) ↔ ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨j, s, h⟩ => let ⟨v, i, h⟩ := block_output_eq_some_iff.1 h; ⟨v, i, h.2.2⟩, fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨s, hs⟩ := (mem_iff_exists_select_by_rank (active_count_le_of_block_vertex hp true) (.inr i)).1 (by simp [activePort, act2, portOutput, hi])
  exact ⟨j, ⟨p, s⟩, block_output_eq_some_iff.2 ⟨v, i, hp, hs, hi⟩⟩

lemma no_block_output_iff (h : UniqueBlockPlacement γ st op GateIndex J M) (t : T) :
    (∀ (j : GateIndex) (s : DyadicOutputIndex J M), blockOutput γ st op j s ≠ some t) ↔ ∀ v i, st v i ≠ some (some t) := by
  simp only [ne_eq, ← not_exists, exists_block_output_iff h]

lemma unique_block_output_of_unique_state (h : UniqueBlockPlacement γ st op GateIndex J M) {t : T} (ht : ∃! p : X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s : GateIndex × DyadicOutputIndex J M, blockOutput γ st op s.1 s.2 = some t := by
  obtain ⟨p, hp, hu⟩ := ht
  obtain ⟨j, s, hs⟩ := (exists_block_output_iff h t).2 ⟨_, _, hp⟩
  refine ⟨(j, s), hs, fun s' hs' => ?_⟩
  obtain ⟨v, i, c1, c2, finiteness_branch_of_auxiliary_results⟩ := block_output_eq_some_iff.1 hs
  obtain ⟨v', i', d1, d2, d3⟩ := block_output_eq_some_iff.1 hs'
  cases (hu (v, i) finiteness_branch_of_auxiliary_results).trans (hu (v', i') d3).symm
  exact output_slot_unique_of_vertex_port h d1 d2 c1 c2

lemma card_block_outputs_le_state_count (h : UniqueBlockPlacement γ st op GateIndex J M) {A : Type} (S : A → T) :
    #{s : GateIndex × DyadicOutputIndex J M | ∃ t, blockOutput γ st op s.1 s.2 = some (S t)} ≤
      #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton' (fun (p : X × Λ) (s : GateIndex × DyadicOutputIndex J M) => blockVertex γ st op s.1 s.2.1 = some p.1 ∧
    selectByRank (activePort st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_) fun p _ s hs s' hs' => ?_
  · obtain ⟨t, ht⟩ := (mem_filter.1 hs).2
    obtain ⟨v, i, c1, c2, finiteness_branch_of_auxiliary_results⟩ := block_output_eq_some_iff.1 ht
    exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, t, finiteness_branch_of_auxiliary_results⟩, c1, c2⟩
  · exact output_slot_unique_of_vertex_port h hs.2.1 hs.2.2 hs'.2.1 hs'.2.2

lemma val_of_nat_active_rank (hγ : 1 ≤ γ) (j : Fin (J + 1)) (b : Bool) (s : Fin (2 ^ j.1 * cond b 1 γ)) :
    (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
  Nat.mod_eq_of_lt (s.2.trans (Nat.lt_succ_of_le (Nat.mul_le_mul (two_pow_mono (by omega)) (by cases b <;> simp [hγ]))))

def vertexSaturatedSum (st : X → Λ → Option (Option T)) (op : X → C → (Λ → LatticeExpression l) → LaurentPoly) (x : T → LatticeExpression l) (v : X) : LaurentPoly :=
  ∑ w : Λ → LatticeExpression l, indicator2 (∀ i, IsSaturated2 x (st v i) (w i)) * ∏ c, op v c w

lemma dyadic_product_eq_block_vertex_prod {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    (hOpEncodable : ∀ v c, op v c = 1 ∨ 𝓜.FieldInequalityAt Λ (op v c)) (x : T → LatticeExpression l) (j : GateIndex) :
    dyadicBlockProduct e cd J M γ (Sum.elim (initialLabelBit e cd γ st op cl j) fun p => (blockOutput γ st op j p.1).elim 0 x p.2) =
      ∏ p : DyadicBlock J M, (blockVertex γ st op j p).elim 1 (vertexSaturatedSum st op x) := by
  simp only [dyadicBlockProduct, Sum.elim_inl, Sum.elim_inr, initialLabelBit, blockOutput, val_of_nat_active_rank hγ _ true, val_of_nat_active_rank hγ _ false]
  refine prod_congr rfl fun p _ => ?_
  rcases hp : blockVertex γ st op j p with _ | v
  · refine (consistent_block_sum_eq_saturated_sum e cd (C := C) (fun _ => none) (fun _ => 1) (fun _ => none) (fun _ => none) hl hc h0
      (fun _ => .inl rfl) (by rintro (_ | _) <;> simp [act2]) (by rintro (_ | _) <;> simp [act2, portOutput]) (by simp)
      x).trans ?_
    simpa [IsSaturated2, funext_iff] using sum_indicator_eq_mul_right (K := LaurentPoly) (0 : Λ → LatticeExpression l) fun _ => 1
  · simp only [Option.elim_some, Option.bind_some]
    exact consistent_block_sum_eq_saturated_sum e cd (st v) (op v) (fun s : Fin (2 ^ p.1.1 * γ) => selectByRank (activePort st op v false) s)
      (fun s : Fin (2 ^ p.1.1 * 1) => selectByRank (activePort st op v true) s) hl hc h0 (hOpEncodable v) (mem_iff_exists_select_by_rank (active_count_le_of_block_vertex hp false))
      (mem_iff_exists_select_by_rank (active_count_le_of_block_vertex hp true)) (fun _ _ _ p q => Fin.ext (select_by_rank_unique_index p q)) x

lemma prod_dyadic_eq_prod_vertex_sums (h : UniqueBlockPlacement γ st op GateIndex J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ) (hOpEncodable : ∀ v c, op v c = 1 ∨ 𝓜.FieldInequalityAt Λ (op v c)) (x : T → LatticeExpression l) :
    ∏ j : GateIndex, dyadicBlockProduct e cd J M γ (Sum.elim (initialLabelBit e cd γ st op cl j) fun p => (blockOutput γ st op j p.1).elim 0 x p.2) =
      ∏ v, vertexSaturatedSum st op x v := by
  simp only [dyadic_product_eq_block_vertex_prod e cd hl hc h0 hγ hOpEncodable]
  rw [← Fintype.prod_prod_type']
  exact prod_option_elim_of_unique_fibers (fun q : GateIndex × DyadicBlock J M => blockVertex γ st op q.1 q.2) _ fun v _ => h v

lemma sum_active_input_count : ∑ v, dist_sq_le_of_segment (activePort st op v false) =
    #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} := by
  simp only [dist_sq_le_of_segment, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib]
  rw [add_comm]
  congr!

lemma sum_active_output_count : ∑ v, dist_sq_le_of_segment (activePort st op v true) = #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [dist_sq_le_of_segment, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp [activePort, act2, portOutput, Option.ne_none_iff_exists', Option.join_eq_some_iff]

lemma output_count_le_of_unique_left {ExtraInput AuxIndex3 : Type} [Fintype ExtraInput] {st : X → Λ → Option (Option (ExtraInput ⊕ AuxIndex3))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card ExtraInput + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine le_trans (card_le_card fun p hp => ?_) ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_image_le (s := univ) (f := fun o => (h o).choose)) _))
  obtain ⟨o | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨o, mem_univ _, ((h o).choose_spec.2 p ht).symm⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)

lemma total_weighted_port_count_le {Z : ℕ} (hγ : 1 ≤ γ) (hDataZ : 1 ≤ Z) (h : card (C ⊕ Λ) ≤ 2 * Z) :
    ∑ v, (γ * (1 + dist_sq_le_of_segment (activePort st op v true)) + dist_sq_le_of_segment (activePort st op v false)) ≤ card X * (5 * Z * γ) := by
  refine sum_le_card_nsmul univ _ _ fun v _ => ?_
  have h1 : dist_sq_le_of_segment (activePort st op v true) ≤ 2 * Z := (card_le_univ _).trans h
  have h2 : dist_sq_le_of_segment (activePort st op v false) ≤ 2 * Z := (card_le_univ _).trans h
  nlinarith [Nat.mul_le_mul_left γ h1, Nat.mul_le_mul_right Z hγ, Nat.mul_le_mul_left γ hDataZ]

end
end AuxiliaryTheory.SignedSumProduct.DyadicPortRouting
