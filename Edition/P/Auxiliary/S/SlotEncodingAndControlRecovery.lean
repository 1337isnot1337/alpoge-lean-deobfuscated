/- Reading edition
Constructs injective encodings of optional names and tags, enumerates internal variables
by selected slots, and bounds the cost of recovering source, cell, and control data.
-/

module

public import P.Auxiliary.W.WiringFromInjectiveTags
public import P.Auxiliary.R.RestrictedGraphComplexity
public import P.Auxiliary.L.LayoutCardinalityBudget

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
variable {𝓛 : LayeredLayout} {BoxInputIndex BoxTagIndex AuxiliaryBounds ι κ : Type}

def optionalNameCode (z : Option 𝓛.IsPlaneNorm) : Option 𝓛.CodeBit → F := z.elim 0 fun n k => k.elim 1 (𝓛.centeredMatrixOfCode n)
def optionalCellCode (z : Option (Fin (𝓛.H + 1))) : Option (Fin 𝓛.b) → F := z.elim 0 fun c k => k.elim 1 (binaryDecode 𝓛.b c)

lemma encoding_injective : (𝓛.centeredMatrixOfCode).Injective := fun _ _ h => Prod.ext (funext fun k => congrFun h (.inl k))
  (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma optionalNameCode_injective : (optionalNameCode (𝓛 := 𝓛)).Injective := by
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (encoding_injective (funext fun k => congrFun h (some k)))

def externalTagEmbedding (ν : BoxInputIndex ≃ Support2 𝓛) : Option BoxInputIndex ↪ (Bool ⊕ 𝓛.CodeBit → F) where
  toFun o k := k.elim (fun b => cond b (optionalNameCode (o.map fun o => outputNode (ν o)) none) (isPrimaryTag ν o))
    fun k => optionalNameCode (o.map fun o => outputNode (ν o)) (some k)
  inj' o o' h := Option.map_injective (outputNode_injective.comp ν.injective) (optionalNameCode_injective (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma externalTagEmbedding_none (ν : BoxInputIndex ≃ Support2 𝓛) : externalTagEmbedding ν none = 0 := by
  funext k; rcases k with (_ | _) | k
  exacts [bool_indicator_of_false (by simp), rfl, rfl]

lemma exists_internal_tag_embedding [Fintype BoxTagIndex] [Fintype AuxiliaryBounds] (h : card BoxTagIndex ≤ 2 ^ card AuxiliaryBounds) :
    ∃ card_fin_fun_le_pow_self : Option BoxTagIndex ↪ (Option AuxiliaryBounds → F), card_fin_fun_le_pow_self none = 0 ∧ ∀ t, card_fin_fun_le_pow_self (some t) none = 1 := by
  obtain ⟨e⟩ : Nonempty (BoxTagIndex ↪ (AuxiliaryBounds → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨⟨fun o => o.elim 0 fun t k => k.elim 1 (e t), ?_⟩, rfl, fun _ => rfl⟩
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (e.injective (funext fun k => congrFun h (some k)))

def combinedTagCode {InputCodeIndex : Type} (c1_2 : Option BoxInputIndex → InputCodeIndex → F) (card_fin_fun_le_pow_self : Option BoxTagIndex → AuxiliaryBounds → F) (z : Option (BoxInputIndex ⊕ BoxTagIndex × Bool)) :
    InputCodeIndex ⊕ AuxiliaryBounds ⊕ Unit → F :=
  Sum.elim (c1_2 (z.bind Sum.getLeft?)) (Sum.elim (card_fin_fun_le_pow_self ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    indicator2 ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma combinedTagCode_injective {InputCodeIndex : Type} (c1_2 : Option BoxInputIndex ↪ (InputCodeIndex → F)) (card_fin_fun_le_pow_self : Option BoxTagIndex ↪ (AuxiliaryBounds → F)) :
    (combinedTagCode c1_2 card_fin_fun_le_pow_self).Injective := fun z z' h => by
  have h1 := c1_2.injective (funext fun k => congrFun h (.inl k))
  have h2 := card_fin_fun_le_pow_self.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  simp only [combinedTagCode, Sum.elim_inr, eq_indicator_iff_one_iff, indicator_eq_one_iff] at h3
  rcases z with _ | o | ⟨t, _ | _⟩ <;> rcases z' with _ | o' | ⟨t', _ | _⟩ <;> simp_all

def internalSlotName (tg : 𝓛.GateIndex → 𝓛.BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)) (i : RadiusVectorIndex 𝓛) : Option BoxTagIndex :=
  (selectByRank (fun s : 𝓛.GateIndex × 𝓛.BoxRow => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma valid_internal_slot_enumeration [Fintype BoxTagIndex] {gateValues : 𝓛.GateIndex → 𝓛.BoxOutputIndex → F} {tg : 𝓛.GateIndex → 𝓛.BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)}
    {E : (𝓛.GateInput → F) → LaurentPoly} {v : (BoxInputIndex → LatticeExpression (𝓛.l + 1)) → LaurentPoly} (hw : IsTaggedContraction E gateValues tg v)
    (h : #{s : 𝓛.GateIndex × 𝓛.BoxRow | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.firstRadius * 2 ^ 𝓛.T) :
    IsTagAssignment tg (internalSlotName tg) := by
  let S := fun s : 𝓛.GateIndex × 𝓛.BoxRow => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true
  have k : ∀ i t, internalSlotName tg i = some t ↔
      ∃ s : 𝓛.GateIndex × 𝓛.BoxRow, tg s.1 s.2 = some (.inr (t, true)) ∧ growthRate S s = Fintype.equivFin _ i := fun i t => by
    simp only [internalSlotName, Option.bind_eq_some_iff (f := fun s : 𝓛.GateIndex × 𝓛.BoxRow => Option.map _ _), select_by_rank_eq_some_iff]
    refine exists_congr fun s => ?_
    rcases tg s.1 s.2 with _ | o | ⟨t', _ | _⟩ <;> simp [S, and_comm]
  refine ⟨fun i i' t a a' => ?_, fun t => ⟨fun ⟨i, a⟩ => let ⟨s, b, _⟩ := (k i t).1 a; ⟨_, _, b⟩, fun ⟨j, s, a⟩ => ?_⟩⟩
  · obtain ⟨s, b, c⟩ := (k i t).1 a
    obtain ⟨s', b', c'⟩ := (k i' t).1 a'
    obtain rfl : s = s' := Prod.ext (tag_injective hw b b').1 (tag_injective hw b b').2
    exact (Fintype.equivFin _).injective (Fin.ext (c.symm.trans c'))
  · have : growthRate S (j, s) < card (RadiusVectorIndex 𝓛) := by
      refine (rank_lt_card (by simp [S, a])).trans_le ((card_le_card fun p => ?_).trans (h.trans_eq (by simp [mul_comm])))
      simp only [mem_filter, mem_univ, true_and, S]
      rcases tg p.1 p.2 with _ | o | t' <;> simp
    exact ⟨(Fintype.equivFin _).symm ⟨_, this⟩, (k _ t).2 ⟨(j, s), a, by simp⟩⟩

variable [Fintype BoxTagIndex] [Fintype AuxiliaryBounds] {ν : BoxInputIndex ≃ Support2 𝓛} {card_fin_fun_le_pow_self : Option BoxTagIndex ↪ (Option AuxiliaryBounds → F)} {TaggedIndex : (ι → F) → Prop}
  {gateValues : (ι → F) → 𝓛.GateIndex → 𝓛.BoxOutputIndex → F} {tg : (ι → F) → 𝓛.GateIndex → 𝓛.BoxRow → Option (BoxInputIndex ⊕ BoxTagIndex × Bool)}
  {E : (𝓛.GateInput → F) → LaurentPoly} {v : (ι → F) → (BoxInputIndex → LatticeExpression (𝓛.l + 1)) → LaurentPoly} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {vertexAtPlace : (ι → F) → RadiusVectorIndex 𝓛 → Option BoxTagIndex}

lemma extend_by_internal_slot_codes (h : HasGraphOn TaggedIndex s a) (c0 : card_fin_fun_le_pow_self none = 0) (rk : 𝓛.GateIndex × 𝓛.BoxRow → (Bool ⊕ 𝓛.CodeBit) ⊕ Option AuxiliaryBounds ⊕ Unit → κ)
    (hk : ∀ x, TaggedIndex x → ∀ p k, a x (rk p k) = combinedTagCode (externalTagEmbedding ν) card_fin_fun_le_pow_self (tg x p.1 p.2) k)
    (h1 : card (𝓛.GateIndex × 𝓛.BoxRow) + card (RadiusVectorIndex 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card AuxiliaryBounds + σ + 10 ^ 5 ≤ q) :
    HasGraphOn TaggedIndex (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (RadiusVectorIndex 𝓛)) × Option AuxiliaryBounds =>
      card_fin_fun_le_pow_self (internalSlotName (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  refine (h.extend_by_composition (hasGraphSizeBound.valueAtRank (J := 𝓛.GateIndex × 𝓛.BoxRow) (h1.trans h2) (fun p => rk p (.inr (.inr ())))
    fun p (k : Option AuxiliaryBounds) => rk p (.inr (.inl k)))
    fun x hx => funext fun p => ?_).le ?_ fun _ _ => rfl
  · simp only [hk x hx, combinedTagCode, Sum.elim_inr, Sum.elim_inl, indicator_eq_one_eq_prop, selected_value_eq_option_elim, internalSlotName, Equiv.apply_symm_apply]
    cases selectByRank (J := 𝓛.GateIndex × 𝓛.BoxRow) _ p.1.1 <;> simp [c0]
  · calc _ ≤ s + q * N * q * q ^ 2 := by rw [Fintype.card_option]; gcongr <;> omega
      _ = _ := by ring

variable (hw : ∀ x, TaggedIndex x → IsTaggedContraction E (gateValues x) (tg x) (v x)) (ho : ∀ x, TaggedIndex x → IsTagAssignment (tg x) (vertexAtPlace x))
  (c0 : card_fin_fun_le_pow_self none = 0) (c1 : ∀ t, card_fin_fun_le_pow_self (some t) none = 1) (isAscending : RadiusVectorIndex 𝓛 → Option AuxiliaryBounds → κ)
  (hr : ∀ x, TaggedIndex x → ∀ i k, a x (isAscending i k) = card_fin_fun_le_pow_self (vertexAtPlace x i) k)
include hw ho c0 c1 hr

lemma extend_by_source_codes (h : HasGraphOn TaggedIndex s a) (k₀ : κ)
    (rk : 𝓛.GateIndex × 𝓛.BoxRow → (Bool ⊕ 𝓛.CodeBit) ⊕ Option AuxiliaryBounds ⊕ Unit → κ)
    (hk : ∀ x, TaggedIndex x → ∀ p k, a x (rk p k) = combinedTagCode (externalTagEmbedding ν) card_fin_fun_le_pow_self (tg x p.1 p.2) k)
    (h1 : 2 * (card (𝓛.GateIndex × 𝓛.BoxRow) + card (RadiusVectorIndex 𝓛)) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card AuxiliaryBounds + 4 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : HasGraphOn TaggedIndex (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : (𝓛.GateIndex × 𝓛.BoxRow) × Option 𝓛.CodeBit =>
      optionalNameCode ((buildWiring ν (vertexAtPlace x) (gateValues x) (tg x)).src p.1.1 p.1.2) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine h.extend_by_keyed_lookup (D := 𝓛.GateIndex × 𝓛.BoxRow ⊕ RadiusVectorIndex 𝓛 × Bool) (fun y p k => y (rk p k))
    (fun y => Sum.elim (fun p => Sum.elim (fun k => y (rk p (.inl k))) 0) fun i =>
      Sum.elim 0 (Sum.elim (fun k => y (isAscending i.1 k)) fun _ => y (isAscending i.1 none) * indicator2 (i.2 = true)))
    (fun y => Sum.elim (fun p k => y (rk p (.inl (k.elim (.inl true) .inr)))) fun i k =>
      y (isAscending i.1 none) * optionalNameCode (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun _ _ => .coord3 _) ?_ ?_ (combinedTagCode_injective (externalTagEmbedding ν) card_fin_fun_le_pow_self) (fun x z => optionalNameCode (z.bind (tagNode ν (vertexAtPlace x))))
    (fun x p => tg x p.1 p.2) (fun x => Sum.elim (fun p => ((tg x p.1 p.2).bind Sum.getLeft?).map .inl)
      fun i => (vertexAtPlace x i.1).map fun t => .inr (t, i.2))
    (fun x hx p => funext (hk x hx p)) (fun x hx => ?_) (fun x hx p => ?_) (by simp at h1 ⊢; omega) h2
    (by simp; omega) h4 (by omega)
  · rintro (p | i) (k | k | k)
    exacts [.coord3 _, .const _, .const _, .const _, .coord3 _, (DependsOnOneCoord.coord3 _).map (· * _)]
  · rintro (p | i) k
    exacts [.coord3 _, (DependsOnOneCoord.coord3 _).map (· * _)]
  · rintro (p | ⟨i, b⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr, hk x hx, hr x hx, combinedTagCode]
    · rcases (tg x p.1 p.2).bind Sum.getLeft? with _ | o
      · refine ⟨funext ?_, funext fun k => congrFun (externalTagEmbedding_none ν) _⟩
        rintro (k | k | k) <;> simp [c0]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c0]
        · rw [Option.map_some, Option.bind_some, tagNode_inl (ho x hx)]; cases k <;> rfl
    · rcases e : vertexAtPlace x i with _ | t
      · refine ⟨funext ?_, funext fun k => by simp [c0, optionalNameCode]⟩
        rintro (k | k | k) <;> simp [c0, externalTagEmbedding_none]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c1, externalTagEmbedding_none]
        · rw [Option.map_some, Option.bind_some, tagNode_inr (ho x hx) e, c1, one_mul]
  · rcases e : tg x p.1 p.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl p, by simp [e]⟩
    · exact ⟨.inl p, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (exists_slot_iff_exists_tag (ho x hx) (hw x hx) t b).2 ⟨_, _, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩

lemma extend_by_cell_codes (h : HasGraphOn TaggedIndex s a) (k₀ : κ) (project2 : 𝓛.GateIndex × 𝓛.BoxRow → Option 𝓛.CodeBit → κ)
    (hs : ∀ x, TaggedIndex x → ∀ p k, a x (project2 p k) = optionalNameCode ((buildWiring ν (vertexAtPlace x) (gateValues x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.IsPlaneNorm + card (𝓛.GateIndex × 𝓛.BoxRow) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : HasGraphOn TaggedIndex (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.IsPlaneNorm × Option (Fin 𝓛.b) =>
      optionalCellCode ((buildWiring ν (vertexAtPlace x) (gateValues x) (tg x)).layerOf p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.extend_by_keyed_lookup (D := Option (𝓛.GateIndex × 𝓛.BoxRow)) (σ := σ) (N := N) (q := q)
    (fun y (n : 𝓛.IsPlaneNorm) k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (isAscending (n.1, r.1) none)) fun _ => 1) *
      optionalNameCode (some n) k)
    (fun y d => d.elim 0 fun p k => y (project2 p k)) (fun y d => d.elim 0 fun p k => y (project2 p none) * optionalCellCode (some p.1.2.1) k)
    ?_ ?_ ?_ optionalNameCode_injective (fun x z => optionalCellCode (z.bind (buildWiring ν (vertexAtPlace x) (gateValues x) (tg x)).layerOf))
    (fun x n => (nodeTag ν (vertexAtPlace x) n).map fun _ => n)
    (fun x d => d.bind fun p => (buildWiring ν (vertexAtPlace x) (gateValues x) (tg x)).src p.1 p.2)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx n => ?_) (by rw [Fintype.card_option]; omega) h2
    (by simp; omega) h4 (by omega)).le le_rfl fun x hx => congrArg _ (funext fun p => ?_)
  · rintro ⟨g, w | r | c⟩ k
    exacts [.const _, (DependsOnOneCoord.coord3 _).map (· * _), .const _]
  · rintro (_ | p) k
    exacts [.const _, .coord3 _]
  · rintro (_ | p) k
    exacts [.const _, (DependsOnOneCoord.coord3 _).map (· * _)]
  · rintro ⟨g, w | r | c⟩ <;> funext k <;> simp only [nodeTag, Sum.elim_inl, Sum.elim_inr, hr x hx]
    · simp
    · cases vertexAtPlace x (g, r.1) <;> simp [c0, c1, optionalNameCode]
    · simp
  · rintro (_ | p)
    · exact ⟨rfl, rfl⟩
    refine ⟨funext (hs x hx p), funext fun k => ?_⟩
    simp only [Option.elim_some, Option.bind_some, hs x hx]
    rcases e : (buildWiring ν (vertexAtPlace x) (gateValues x) (tg x)).src p.1 p.2 with _ | n
    · simp [optionalNameCode, optionalCellCode]
    · simp [optionalNameCode, layer_of_src_eq_some (ho x hx) (hw x hx) e]
  · rcases e : nodeTag ν (vertexAtPlace x) n with _ | z
    · exact ⟨none, rfl⟩
    · obtain ⟨j, t, b⟩ := exists_tag_of_nodeTag (ho x hx) (hw x hx) e
      exact ⟨some (j, t), (buildWiring_src_eq_some_iff (ho x hx)).2 ⟨z, b, e⟩⟩
  · rcases e : nodeTag ν (vertexAtPlace x) p.1 with _ | z
    · rw [(layer_eq_none_iff (ho x hx) (hw x hx)).2 e]; rfl
    · rfl

omit ho isAscending hr in
theorem control (hF : hasGraphSizeBound s fun x => encodeNetwork (externalTagEmbedding ν) card_fin_fun_le_pow_self (gateValues x) (tg x))
    (hc : ∀ x, TaggedIndex x → #{p : 𝓛.GateIndex × 𝓛.BoxRow | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.firstRadius * 2 ^ 𝓛.T)
    (h1 : LayoutSizeBound 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card AuxiliaryBounds + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    HasGraphOn TaggedIndex (s + N * q ^ 100) fun x (y : BinaryVector 𝓛.T × Option _) =>
      y.2.elim 1 ((buildWiring ν (internalSlotName (tg x)) (gateValues x) (tg x)).wiringCode y.1) := by
  have ho := fun x hx => valid_internal_slot_enumeration (hw x hx) (hc x hx)
  have n1 := h1.card_gate_row_add_card_le
  have hDerived := h1.card_planeNorm_succ_le_two_mul
  have hConstExtension := (hF.on (TaggedIndex := TaggedIndex)).extend_by_composition (g := fun _ (_ : Unit) => 1) (hasGraphSizeBound.graph_size_of_finite_lookup Empty.elim fun _ => 1) fun _ _ => rfl
  have g1 := extend_by_internal_slot_codes (tg := tg) (ν := ν) (N := 3 * N) (q := q) hConstExtension c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have g2 := extend_by_source_codes (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) g1 (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have hIndexAux := extend_by_cell_codes (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) g2 (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (hIndexAux.proj fun y : BinaryVector 𝓛.T × Option _ => y.2.elim (.inl (.inl (.inl (.inr ())))) (Sum.elim
    (fun k => k.2.elim (fun i => .inl (.inl (.inl (.inl ((y.1, k.1), .inl i)))))
      fun i => .inl (.inr (((y.1, k.1), i.1), i.2))) fun k => .inr ((y.1, k.1), k.2))).le
    (h1.total_layout_size_le (by omega)) fun x _ => funext ?_
  rintro ⟨g, _ | ⟨j, i | ⟨i, k⟩⟩ | ⟨n, k⟩⟩
  · rfl
  · rfl
  · simp only [Wiring.wiringCode, optionalNameCode, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    cases Wiring.src _ _ _ <;> rfl
  · simp only [Wiring.wiringCode, optionalCellCode, Option.elim_some, Sum.elim_inr]
    cases Wiring.layerOf _ _ <;> rfl

end WiringConstruction
end
end AuxiliaryTheory.SignedSumProduct
