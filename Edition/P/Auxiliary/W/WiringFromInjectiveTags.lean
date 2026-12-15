/- Reading edition
Constructs a layered wiring from an injective tag assignment by inverting a node-tagging
map, then verifies source uniqueness, layer assignments, layer counting bounds, validity
and the resulting value formula.
-/

module

public import P.Auxiliary.L.LayeredLayoutAndWirings

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.empty2

namespace WiringConstruction
variable {𝓛 : LayeredLayout} {BoxInputIndex BoxTagIndex : Type}

abbrev Support2 (𝓛 : LayeredLayout) := BinaryVector 𝓛.T × (𝓛.Cell2 ⊕ Fin 𝓛.auxWidth)
abbrev RadiusVectorIndex (𝓛 : LayeredLayout) := BinaryVector 𝓛.T × Fin 𝓛.firstRadius

structure IsTagAssignment {GateIndex BoxRow I : Type} (tg : GateIndex → BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)) (vertexAtPlace : I → Option BoxTagIndex) : Prop where
  inj : ∀ i i' t, vertexAtPlace i = some t → vertexAtPlace i' = some t → i = i'
  used : ∀ t, (∃ i, vertexAtPlace i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))

variable (ν : BoxInputIndex ≃ Support2 𝓛) (vertexAtPlace : RadiusVectorIndex 𝓛 → Option BoxTagIndex)
def nodeTag (n : 𝓛.IsPlaneNorm) : Option (BoxInputIndex ⊕ BoxTagIndex × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (vertexAtPlace (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
def tagNode (z : BoxInputIndex ⊕ BoxTagIndex × Bool) : Option 𝓛.IsPlaneNorm :=
  if h : ∃ n, nodeTag ν vertexAtPlace n = some z then some h.choose else none
def buildWiring (gateValues : 𝓛.GateIndex → 𝓛.BoxOutputIndex → F) (tg : 𝓛.GateIndex → 𝓛.BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)) : Wiring 𝓛 :=
  ⟨gateValues, fun j s => (tg j s).bind (tagNode ν vertexAtPlace)⟩
def isPrimaryTag (o : Option BoxInputIndex) : F := indicator2 (∃ w : BinaryVector 𝓛.T × 𝓛.Cell2, o = some (ν.symm (w.1, .inl w.2)))
def outputNode (o : Support2 𝓛) : 𝓛.IsPlaneNorm := (o.1, o.2.map id .inr)

lemma nodeTag_outputNode (o : BoxInputIndex) : nodeTag ν vertexAtPlace (outputNode (ν o)) = some (.inl o) := by
  obtain ⟨⟨g, q | a⟩, rfl⟩ := ν.symm.surjective o <;> simp [nodeTag, outputNode]
lemma outputNode_injective : (outputNode (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ <;> simp [outputNode]

variable {ν vertexAtPlace} {gateValues : 𝓛.GateIndex → 𝓛.BoxOutputIndex → F} {tg : 𝓛.GateIndex → 𝓛.BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)} (ho : IsTagAssignment tg vertexAtPlace)
include ho

lemma nodeTag_injective {n n' z} (h : nodeTag ν vertexAtPlace n = some z) (h' : nodeTag ν vertexAtPlace n' = some z) : n = n' := by
  rw [← h'] at h
  have hz : nodeTag ν vertexAtPlace n' ≠ none := by simp [h']
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;>
    simp only [nodeTag, Sum.elim_inl, Sum.elim_inr] at h hz
  case inr.inl.inr.inl =>
    rcases e : vertexAtPlace (g, r) with _ | t <;> rcases e' : vertexAtPlace (g', r') with _ | t' <;> simp [e, e'] at h hz
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ho.inj _ _ _ e e')
    rfl
  all_goals first | (simp at h; done) | simpa using h

lemma tagNode_eq_some_iff {z n} : tagNode ν vertexAtPlace z = some n ↔ nodeTag ν vertexAtPlace n = some z := by
  unfold tagNode
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg _ (nodeTag_injective ho h.choose_spec e)⟩
  · simpa using fun e => h ⟨n, e⟩

lemma buildWiring_src_eq_some_iff {j s n} : (buildWiring ν vertexAtPlace gateValues tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ nodeTag ν vertexAtPlace n = some z := by
  simp only [buildWiring, Option.bind_eq_some_iff, tagNode_eq_some_iff ho]

lemma tagNode_inl (o : BoxInputIndex) : tagNode ν vertexAtPlace (.inl o) = some (outputNode (ν o)) := (tagNode_eq_some_iff ho).2 (nodeTag_outputNode ..)
lemma tagNode_inr {i t} (h : vertexAtPlace i = some t) (b) :
    tagNode ν vertexAtPlace (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := (tagNode_eq_some_iff ho).2 (by simp [nodeTag, h])

variable [Fintype BoxTagIndex] {E : (𝓛.GateInput → F) → LaurentPoly} {v : (BoxInputIndex → LatticeExpression (𝓛.l + 1)) → LaurentPoly} (hw : IsTaggedContraction E gateValues tg v)
include hw

omit ho in
lemma tag_injective {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  refine Prod.mk.inj (?_ : (j, s) = (j', s'))
  rcases z with o | ⟨t, b⟩
  · exact (hw.1 o).unique h h'
  · exact ((hw.2.1 t).resolve_right (fun o => o b j s h) b).unique h h'

lemma exists_slot_iff_exists_tag (t b) : (∃ i, vertexAtPlace i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  have k : ∀ b b', (∃ j s, tg j s = some (.inr (t, b))) → ∃ j s, tg j s = some (.inr (t, b')) :=
    fun b b' ⟨j, s, h⟩ => let ⟨p, e, _⟩ := (hw.2.1 t).resolve_right (fun o => o b j s h) b'; ⟨p.1, p.2, e⟩
  exact (ho.used t).trans ⟨k _ _, k _ _⟩

lemma exists_tag_of_nodeTag {n z} (h : nodeTag ν vertexAtPlace n = some z) : ∃ j s, tg j s = some z := by
  rcases z with o | ⟨t, b⟩
  · exact let ⟨p, e, _⟩ := hw.1 o; ⟨p.1, p.2, e⟩
  · refine (exists_slot_iff_exists_tag ho hw t b).1 ?_
    obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [nodeTag] at h
    exact ⟨_, h.1⟩

lemma layer_of_src_eq_some {j s n} (h : (buildWiring ν vertexAtPlace gateValues tg).src j s = some n) :
    (buildWiring ν vertexAtPlace gateValues tg).layerOf n = some j.2.1 := by
  have e : ∃ p : 𝓛.GateIndex × 𝓛.BoxRow, (buildWiring ν vertexAtPlace gateValues tg).src p.1 p.2 = some n := ⟨(j, s), h⟩
  obtain ⟨z, a, b⟩ := (buildWiring_src_eq_some_iff ho).1 h
  obtain ⟨z', a', b'⟩ := (buildWiring_src_eq_some_iff ho).1 e.choose_spec
  obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
  rw [Wiring.layerOf, dite_eq_left e, (tag_injective hw a a').1]

lemma layer_eq_none_iff {n} : (buildWiring ν vertexAtPlace gateValues tg).layerOf n = none ↔ nodeTag ν vertexAtPlace n = none := by
  rcases e : nodeTag ν vertexAtPlace n with _ | z
  · simp [Wiring.layerOf, buildWiring_src_eq_some_iff ho, e]
  · obtain ⟨j, s, h⟩ := exists_tag_of_nodeTag ho hw e
    simp [layer_of_src_eq_some ho hw ((buildWiring_src_eq_some_iff ho).2 ⟨z, h, e⟩)]

lemma exists_tag_of_layer_eq_some {n c} (h : (buildWiring ν vertexAtPlace gateValues tg).layerOf n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = nodeTag ν vertexAtPlace n := by
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (mt (layer_eq_none_iff (ν := ν) (n := n) ho hw).2 (by simp [h]))
  obtain ⟨j, s, a⟩ := exists_tag_of_nodeTag ho hw e
  exact ⟨j, s, Option.some.inj ((layer_of_src_eq_some ho hw ((buildWiring_src_eq_some_iff ho).2 ⟨z, a, e⟩)).symm.trans h), a.trans e.symm⟩

omit ho in
lemma sum_primary_weight_le : ∑ p, wt (fun s => isPrimaryTag ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have e : ∑ p, wt (fun s => isPrimaryTag ν ((tg p s).bind Sum.getLeft?)) =
      #{p : 𝓛.GateIndex × 𝓛.BoxRow | isPrimaryTag ν ((tg p.1 p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := 𝓛.GateIndex)]
  have k : ∀ p : 𝓛.GateIndex × 𝓛.BoxRow, ∃ w : Option (BinaryVector 𝓛.T × 𝓛.Cell2), isPrimaryTag ν ((tg p.1 p.2).bind Sum.getLeft?) = 1 →
      ∃ u, w = some u ∧ tg p.1 p.2 = some (.inl (ν.symm (u.1, .inl u.2))) := fun p => by
    by_cases h : isPrimaryTag ν ((tg p.1 p.2).bind Sum.getLeft?) = 1
    · obtain ⟨u, hu⟩ := indicator_eq_one_iff.1 h
      exact ⟨some u, fun _ => ⟨u, rfl, by simpa [Option.bind_eq_some_iff] using hu⟩⟩
    · exact ⟨none, (absurd · h)⟩
  choose w hw' using k
  rw [e]
  refine (card_le_card_of_injOn (t := univ.map .some) w (fun p hp => ?_) fun p hp p' hp' o => ?_).trans (by simp)
  · obtain ⟨u, a, -⟩ := hw' p (by simpa using hp)
    simp [a]
  · obtain ⟨u, a, b⟩ := hw' p (by simpa using hp)
    obtain ⟨u', a', b'⟩ := hw' p' (by simpa using hp')
    obtain rfl : u = u' := Option.some.inj (a.symm.trans (o.trans a'))
    exact Prod.ext (tag_injective hw b b').1 (tag_injective hw b b').2

lemma card_layer_le_sum_weight (c) : #{o : BinaryVector 𝓛.T × 𝓛.Cell2 | (buildWiring ν vertexAtPlace gateValues tg).layerOf (o.1, .inl o.2) = some c} ≤
    ∑ a : BinaryVector 𝓛.T × 𝓛.BlockIndex, wt fun s => isPrimaryTag ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have e : ∑ a : BinaryVector 𝓛.T × 𝓛.BlockIndex, wt (fun s => isPrimaryTag ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{p : (BinaryVector 𝓛.T × 𝓛.BlockIndex) × 𝓛.BoxRow | isPrimaryTag ν ((tg (p.1.1, c, p.1.2) p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := BinaryVector 𝓛.T × 𝓛.BlockIndex)]
  rw [e, ← card_image_of_injective _ (f := fun o : BinaryVector 𝓛.T × 𝓛.Cell2 =>
    (some (.inl (ν.symm (o.1, .inl o.2))) : Option (BoxInputIndex ⊕ BoxTagIndex × Bool))) (fun o o' h => by simpa [Prod.ext_iff] using h)]
  refine le_trans (card_le_card fun z hz => ?_) (card_image_le (f := fun p => tg (p.1.1, c, p.1.2) p.2))
  obtain ⟨o, h, rfl⟩ := mem_image.1 hz
  obtain ⟨j, s, rfl, a⟩ := exists_tag_of_layer_eq_some ho hw (mem_filter.1 h).2
  refine mem_image.2 ⟨((j.1, j.2.2), s), mem_filter.2 ⟨mem_univ _, ?_⟩, a⟩
  exact indicator_eq_one_iff.2 ⟨o, by rw [show tg _ _ = _ from a]; rfl⟩

lemma buildWiring_isValid (h4 : card 𝓛.BoxRow ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : BinaryVector 𝓛.T × 𝓛.BlockIndex, wt (fun s => isPrimaryTag ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => isPrimaryTag ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.BoxRow) :
    (buildWiring ν vertexAtPlace gateValues tg).withinBounds := by
  refine ⟨fun n j s j' s' h h' => ?_, fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · obtain ⟨z, a, b⟩ := (buildWiring_src_eq_some_iff ho).1 h
    obtain ⟨z', a', b'⟩ := (buildWiring_src_eq_some_iff ho).1 h'
    obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
    exact tag_injective hw a a'
  · simp [layer_eq_none_iff ho hw, nodeTag]
  · simp [layer_eq_none_iff ho hw, nodeTag]
  · simp [layer_eq_none_iff ho hw, nodeTag]
  · refine (card_layer_le_sum_weight ho hw c).trans (Nat.le_of_mul_le_mul_left ((hb c).trans ?_) 𝓛.H.succ_pos)
    have := sum_primary_weight_le (ν := ν) hw
    nlinarith [Nat.mul_le_mul_left (𝓛.H + 1) h4]

lemma buildWiring_val (w : Support2 𝓛 → LatticeExpression (𝓛.l + 1)) : (buildWiring ν vertexAtPlace gateValues tg).val E w = v fun o => w (ν o) := by
  have un : ∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) ↔ ∀ i, vertexAtPlace i ≠ some t := fun t =>
    ⟨fun h i e => let ⟨j, s, a⟩ := (exists_slot_iff_exists_tag ho hw t true).1 ⟨i, e⟩; h _ j s a,
      fun h b j s a => let ⟨i, e⟩ := (exists_slot_iff_exists_tag ho hw t b).2 ⟨j, s, a⟩; h i e⟩
  have cn : ∀ i : RadiusVectorIndex 𝓛, (buildWiring ν vertexAtPlace gateValues tg).layerOf (i.1, .inr (.inl (i.2, false))) = none ↔ vertexAtPlace i = none :=
    fun i => by simp [layer_eq_none_iff ho hw, nodeTag]
  rw [hw.2.2, Wiring.val]
  simp only [un, cn]
  refine (sum_indicator_eq_of_bij_on (fun y i => (vertexAtPlace i).elim 0 y) (fun y _ => ⟨fun i e => by simp [e], ?_⟩)
    (fun y y' h h' e => funext fun t => ?_) fun y h => ?_).symm
  · refine prod_congr rfl fun j _ => congrArg E (congrArg _ (funext fun s => congrFun ?_ s.2))
    simp only [buildWiring]
    rcases e : tg j s.1 with _ | o | ⟨t, b⟩
    · rfl
    · rw [Option.bind_some, tagNode_inl ho]
      simp only [Option.elim_some, Sum.elim_inl]
      obtain ⟨g, q | a⟩ := ν o <;> rfl
    · obtain ⟨i, hi⟩ := (exists_slot_iff_exists_tag ho hw t b).2 ⟨_, _, e⟩
      rw [Option.bind_some, tagNode_inr ho hi]
      simp [hi]
  · by_cases q : ∃ i, vertexAtPlace i = some t
    · obtain ⟨i, hi⟩ := q
      simpa [hi] using congrFun e i
    · rw [h t (not_exists.1 q), h' t (not_exists.1 q)]
  · refine ⟨fun t => if q : ∃ i, vertexAtPlace i = some t then y q.choose else 0, fun t q => dite_eq_right (not_exists.2 q),
      funext fun i => ?_⟩
    rcases e : vertexAtPlace i with _ | t
    · exact (h i e).symm
    · have q : ∃ i, vertexAtPlace i = some t := ⟨i, e⟩
      rw [Option.elim_some, dite_eq_left q, ho.inj _ _ _ q.choose_spec e]

end WiringConstruction
end
end AuxiliaryTheory.SignedSumProduct
