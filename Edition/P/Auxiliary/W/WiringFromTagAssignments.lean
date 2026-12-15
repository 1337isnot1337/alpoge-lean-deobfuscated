/- Reading edition
Builds a layered wiring from a gate tagging and an injective tag assignment, proving that
node tags and sources are injective, describing layers, bounding per-layer weight, and
confirming that the wiring is valid and evaluates correctly.
-/

module
public import P.Auxiliary.L.LayeredLayoutAndWiringsPart2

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

namespace LayoutEncoding
variable {𝓛 : LayeredLayout} {ExtraInput ExtraIndex : Type}

abbrev Support2 (𝓛 : LayeredLayout) := BinaryVector 𝓛.T × (𝓛.Cell2 ⊕ Fin 𝓛.layoutScale)
abbrev RadiusVectorIndex (𝓛 : LayeredLayout) := BinaryVector 𝓛.T × Fin 𝓛.firstRadius

structure IsTagAssignment {GateIndex BoxRow I : Type} (tg : GateIndex → BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool)) (vertexAtPlace : I → Option ExtraIndex) : Prop where
  inj : ∀ i i' t, vertexAtPlace i = some t → vertexAtPlace i' = some t → i = i'
  used : ∀ t, (∃ i, vertexAtPlace i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))

variable (ν : ExtraInput ≃ Support2 𝓛) (vertexAtPlace : RadiusVectorIndex 𝓛 → Option ExtraIndex)
def nodeTag (n : 𝓛.IsPlaneNorm) : Option (ExtraInput ⊕ ExtraIndex × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (vertexAtPlace (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
def tagNode (z : ExtraInput ⊕ ExtraIndex × Bool) : Option 𝓛.IsPlaneNorm :=
  if h : ∃ n, nodeTag ν vertexAtPlace n = some z then some h.choose else none
def buildWiring (gateCoeffs : 𝓛.GateIndex → 𝓛.WireIndex → F) (tg : 𝓛.GateIndex → 𝓛.BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool)) : Wiring 𝓛 :=
  ⟨gateCoeffs, fun j s => (tg j s).bind (tagNode ν vertexAtPlace)⟩
def isPrimaryTag (o : Option ExtraInput) : F := indicator2 (∃ w : BinaryVector 𝓛.T × 𝓛.Cell2, o = some (ν.symm (w.1, .inl w.2)))
def outputNode (o : Support2 𝓛) : 𝓛.IsPlaneNorm := (o.1, o.2.map id .inr)

lemma nodeTag_outputNode (o : ExtraInput) : nodeTag ν vertexAtPlace (outputNode (ν o)) = some (.inl o) := by
  rcases hx : ν o with ⟨g, q | a⟩ <;> simp [nodeTag, outputNode, ← hx]
lemma outputNode_injective : (outputNode (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ h <;> simp_all [outputNode]

variable {ν vertexAtPlace} {gateCoeffs : 𝓛.GateIndex → 𝓛.WireIndex → F} {tg : 𝓛.GateIndex → 𝓛.BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool)} (ho : IsTagAssignment tg vertexAtPlace)
include ho

lemma nodeTag_injective {n n' z} (h : nodeTag ν vertexAtPlace n = some z) (h' : nodeTag ν vertexAtPlace n' = some z) : n = n' := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;> rcases z with o | ⟨t, c⟩ <;>
    simp [nodeTag] at h h' <;> first | (have := ho.inj _ _ _ h.1 h'.1; simp_all) | (subst h; simp_all)

lemma tagNode_eq_some_iff {z n} : tagNode ν vertexAtPlace z = some n ↔ nodeTag ν vertexAtPlace n = some z := by
  unfold tagNode
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun hn => congrArg some (nodeTag_injective ho h.choose_spec hn)⟩
  · exact ⟨fun e => absurd e (by simp), fun hn => absurd ⟨n, hn⟩ h⟩

lemma buildWiring_src_eq_some_iff {j s n} : (buildWiring ν vertexAtPlace gateCoeffs tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ nodeTag ν vertexAtPlace n = some z := by
  simp only [buildWiring, Option.bind_eq_some_iff, tagNode_eq_some_iff ho]

lemma tagNode_inl (o : ExtraInput) : tagNode ν vertexAtPlace (.inl o) = some (outputNode (ν o)) := by
  exact (tagNode_eq_some_iff ho).2 (nodeTag_outputNode ν vertexAtPlace o)
lemma tagNode_inr {i t} (h : vertexAtPlace i = some t) (b) :
    tagNode ν vertexAtPlace (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := by
  exact (tagNode_eq_some_iff ho).2 (by simp [nodeTag, h])

variable [Fintype ExtraIndex] {E : (𝓛.GateInput → F) → LaurentPoly} {v : (ExtraInput → LatticeExpression (𝓛.l + 1)) → LaurentPoly} (hw : IsTaggedContraction E gateCoeffs tg v)
include hw

omit ho in
lemma tag_injective {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  have key : ((j, s) : 𝓛.GateIndex × 𝓛.BoxRow) = (j', s') := by
    rcases z with o | ⟨t, b⟩
    · exact (hw.1 o).unique h h'
    · exact (((hw.2.1 t).resolve_right fun hn => hn b j s h) b).unique h h'
  simpa using key

lemma exists_slot_iff_exists_tag (t b) : (∃ i, vertexAtPlace i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  rw [ho.used t]
  rcases hw.2.1 t with h | h
  · exact ⟨fun _ => (h b).exists.elim fun _ hs => ⟨_, _, hs⟩, fun _ => (h true).exists.elim fun _ hs => ⟨_, _, hs⟩⟩
  · exact ⟨fun ⟨j, s, hs⟩ => (h true j s hs).elim, fun ⟨j, s, hs⟩ => (h b j s hs).elim⟩

lemma exists_tag_of_nodeTag {n z} (h : nodeTag ν vertexAtPlace n = some z) : ∃ j s, tg j s = some z := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [nodeTag] at h
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩
  · obtain ⟨t, ht, rfl⟩ := h; exact (exists_slot_iff_exists_tag ho hw t b).1 ⟨_, ht⟩
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩

private lemma build_wiring_src_injective {j s j' s' n} (h : (buildWiring ν vertexAtPlace gateCoeffs tg).src j s = some n)
    (h' : (buildWiring ν vertexAtPlace gateCoeffs tg).src j' s' = some n) : j = j' ∧ s = s' := by
  obtain ⟨z, hz, hn⟩ := (buildWiring_src_eq_some_iff ho).1 h
  obtain ⟨z', hz', hn'⟩ := (buildWiring_src_eq_some_iff ho).1 h'
  obtain rfl : z = z' := Option.some.inj (hn.symm.trans hn')
  exact tag_injective hw hz hz'

lemma layer_of_src_eq_some {j s n} (h : (buildWiring ν vertexAtPlace gateCoeffs tg).src j s = some n) :
    (buildWiring ν vertexAtPlace gateCoeffs tg).layerOf n = some j.2.1 := by
  have he : ∃ s : 𝓛.GateIndex × 𝓛.BoxRow, (buildWiring ν vertexAtPlace gateCoeffs tg).src s.1 s.2 = some n := ⟨(j, s), h⟩
  rw [Wiring.layerOf, dite_eq_left he, (build_wiring_src_injective ho hw he.choose_spec h).1]

lemma layer_eq_none_iff {n} : (buildWiring ν vertexAtPlace gateCoeffs tg).layerOf n = none ↔ nodeTag ν vertexAtPlace n = none := by
  refine ⟨fun h => by_contra fun hn => ?_, fun h => dite_eq_right fun ⟨⟨j, s⟩, hs⟩ => ?_⟩
  · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨j, s, hs⟩ := exists_tag_of_nodeTag ho hw hz
    simp [layer_of_src_eq_some ho hw ((buildWiring_src_eq_some_iff ho).2 ⟨z, hs, hz⟩)] at h
  · obtain ⟨z, -, hz⟩ := (buildWiring_src_eq_some_iff ho).1 hs
    simp [h] at hz

lemma exists_tag_of_layer_eq_some {n c} (h : (buildWiring ν vertexAtPlace gateCoeffs tg).layerOf n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = nodeTag ν vertexAtPlace n := by
  have hVertexResultNeNone : nodeTag ν vertexAtPlace n ≠ none := fun hn => by simp [(layer_eq_none_iff ho hw).2 hn] at h
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hVertexResultNeNone
  obtain ⟨j, s, hs⟩ := exists_tag_of_nodeTag ho hw hz
  refine ⟨j, s, ?_, hs.trans hz.symm⟩
  rw [layer_of_src_eq_some ho hw ((buildWiring_src_eq_some_iff ho).2 ⟨z, hs, hz⟩)] at h
  exact Option.some.inj h

omit ho in
lemma sum_primary_weight_le : ∑ p, wt (fun s => isPrimaryTag ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have hsum : ∑ p, wt (fun s => isPrimaryTag ν ((tg p s).bind Sum.getLeft?)) =
      #{x : 𝓛.GateIndex × 𝓛.BoxRow | isPrimaryTag ν ((tg x.1 x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #((univ : Finset (BinaryVector 𝓛.T × 𝓛.Cell2)).image
        fun w => (some (.inl (ν.symm (w.1, .inl w.2))) : Option (ExtraInput ⊕ ExtraIndex × Bool))) := by
        refine card_le_card_of_injOn (fun x => tg x.1 x.2) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and, isPrimaryTag, indicator_eq_one_iff, Option.bind_eq_some_iff,
            Sum.getLeft?_eq_some_iff] at hx
          obtain ⟨w, z, hz, rfl⟩ := hx
          simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
          exact ⟨w, hz.symm⟩
        · simp only [mem_coe, mem_filter, mem_univ, true_and, isPrimaryTag, indicator_eq_one_iff, Option.bind_eq_some_iff] at hx
          obtain ⟨w, z, hz, -⟩ := hx
          obtain ⟨h1, h2⟩ := tag_injective hw hz (by rw [← show tg x.1 x.2 = tg y.1 y.2 from hxy]; exact hz)
          exact Prod.ext h1 h2
    _ ≤ #(univ : Finset (BinaryVector 𝓛.T × 𝓛.Cell2)) := card_image_le
    _ = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by simp

lemma card_layer_le_sum_weight (c) : #{o : BinaryVector 𝓛.T × 𝓛.Cell2 | (buildWiring ν vertexAtPlace gateCoeffs tg).layerOf (o.1, .inl o.2) = some c} ≤
    ∑ a : BinaryVector 𝓛.T × 𝓛.BlockIndex, wt fun s => isPrimaryTag ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have hsum : ∑ a : BinaryVector 𝓛.T × 𝓛.BlockIndex, wt (fun s => isPrimaryTag ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{x : (BinaryVector 𝓛.T × 𝓛.BlockIndex) × 𝓛.BoxRow | isPrimaryTag ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #(((univ : Finset ((BinaryVector 𝓛.T × 𝓛.BlockIndex) × 𝓛.BoxRow)).filter
        fun x => isPrimaryTag ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1).image
        fun x => tg (x.1.1, c, x.1.2) x.2) := by
        refine card_le_card_of_injOn (fun o => (some (.inl (ν.symm (o.1, .inl o.2))) : Option (ExtraInput ⊕ ExtraIndex × Bool)))
          (fun o ho' => ?_) (fun o _ o' _ h => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and] at ho'
          obtain ⟨j, s, rfl, hs⟩ := exists_tag_of_layer_eq_some ho hw ho'
          simp only [coe_image, coe_filter, mem_univ, true_and, Set.mem_image]
          refine ⟨((j.1, j.2.2), s), ?_, hs.trans (by simp [nodeTag])⟩
          simp only [isPrimaryTag, indicator_eq_one_iff]
          exact ⟨o, by simp [hs, nodeTag]⟩
        · simpa [Prod.ext_iff] using h
    _ ≤ _ := card_image_le

lemma buildWiring_isValid (h4 : card 𝓛.BoxRow ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : BinaryVector 𝓛.T × 𝓛.BlockIndex, wt (fun s => isPrimaryTag ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => isPrimaryTag ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.BoxRow) :
    (buildWiring ν vertexAtPlace gateCoeffs tg).withinBounds := by
  refine ⟨fun n j s j' s' h h' => build_wiring_src_injective ho hw h h', fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · simp [layer_eq_none_iff ho hw, nodeTag]
  · simp [layer_eq_none_iff ho hw, nodeTag]
  · simp [layer_eq_none_iff ho hw, nodeTag]
  · refine (card_layer_le_sum_weight ho hw c).trans (Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos 𝓛.H))
    calc _ ≤ _ := hb c
      _ ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + (𝓛.H + 1) * 2 ^ 𝓛.T :=
        Nat.add_le_add (sum_primary_weight_le hw) (Nat.mul_le_mul_left _ h4)
      _ = (𝓛.H + 1) * ((𝓛.π + 1) * 2 ^ 𝓛.T) := by ring

lemma buildWiring_val (w : Support2 𝓛 → LatticeExpression (𝓛.l + 1)) : (buildWiring ν vertexAtPlace gateCoeffs tg).val E w = v fun o => w (ν o) := by
  have hWiringNoneIffVertexNone : ∀ i, (buildWiring ν vertexAtPlace gateCoeffs tg).layerOf (i.1, .inr (.inl (i.2, false))) = none ↔ vertexAtPlace i = none :=
    fun i => by rw [layer_eq_none_iff ho hw]; simp [nodeTag]
  have hWiringSrcEval : ∀ (y : ExtraIndex → LatticeExpression (𝓛.l + 1)) j s, ((buildWiring ν vertexAtPlace gateCoeffs tg).src j s).elim 0
      (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => (vertexAtPlace (n.1, r.1)).elim 0 y) fun a => w (n.1, .inr a))) =
      (tg j s).elim 0 (Sum.elim (fun o => w (ν o)) fun t => y t.1) := by
    intro y j s
    rcases hz : tg j s with _ | o | ⟨t, b⟩
    · simp [buildWiring, hz]
    · rw [show (buildWiring ν vertexAtPlace gateCoeffs tg).src j s = some (outputNode (ν o)) by simp [buildWiring, hz, tagNode_inl ho]]
      rcases hx : ν o with ⟨g, q | a⟩ <;> simp [outputNode, hx]
    · obtain ⟨i, hi⟩ := (exists_slot_iff_exists_tag ho hw t b).2 ⟨j, s, hz⟩
      rw [show (buildWiring ν vertexAtPlace gateCoeffs tg).src j s = some (i.1, .inr (.inl (i.2, b))) by simp [buildWiring, hz, tagNode_inr ho hi]]
      simp [hi]
  rw [hw.2.2, Wiring.val]
  symm
  refine sum_indicator_eq_of_bij_on (fun y i => (vertexAtPlace i).elim 0 y) (fun y _ => ⟨fun i hi => ?_, ?_⟩) (fun a b ha hb hab => ?_)
    (fun y' hy' => ?_)
  · simp [(hWiringNoneIffVertexNone i).1 hi]
  · refine Finset.prod_congr rfl fun j _ => congrArg E (funext fun p => ?_)
    rcases p with _ | ⟨s, k⟩
    · rfl
    · exact congrFun (hWiringSrcEval y j s) k
  · funext t
    by_cases ht : ∃ i, vertexAtPlace i = some t
    · obtain ⟨i, hi⟩ := ht
      simpa [hi] using congrFun hab i
    · have hn : ∀ b' j s, tg j s ≠ some (.inr (t, b')) := fun b' j s h => ht ((exists_slot_iff_exists_tag ho hw t b').2 ⟨j, s, h⟩)
      rw [ha t hn, hb t hn]
  · refine ⟨fun t => if h : ∃ i, vertexAtPlace i = some t then y' h.choose else 0, fun t ht => ?_, funext fun i => ?_⟩
    · dsimp only
      rw [dite_eq_right]
      rintro ⟨i, hi⟩
      obtain ⟨j, s, h⟩ := (exists_slot_iff_exists_tag ho hw t true).1 ⟨i, hi⟩
      exact ht true j s h
    · rcases hi : vertexAtPlace i with _ | t
      · exact (hy' i ((hWiringNoneIffVertexNone i).2 hi)).symm
      · have h : ∃ i, vertexAtPlace i = some t := ⟨i, hi⟩
        simp only [Option.elim, dite_eq_left h]
        rw [ho.inj _ _ t h.choose_spec hi]

end LayoutEncoding
end
end AuxiliaryTheory.SignedSumProduct
