/- Reading edition
Constructs injective tag encodings and combines graph bounds for internal slots, source
names, and layer codes to control the resulting wiring records.
-/

module
public import P.Auxiliary.W.WiringFromTagAssignments
public import P.Auxiliary.R.RestrictedGraphRepresentationBounds
public import P.Auxiliary.L.LayoutCardinalityBudgetBounds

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
variable {𝓛 : LayeredLayout} {ExtraInput boxTagIndex AuxiliaryBounds ι κ : Type}

def optionalNameCode (z : Option 𝓛.IsPlaneNorm) : Option 𝓛.CodeBit → F := z.elim 0 fun n k => k.elim 1 (𝓛.centeredMatrixOfCode n)
def optionalCellCode (z : Option (Fin (𝓛.H + 1))) : Option (Fin 𝓛.b) → F := z.elim 0 fun c k => k.elim 1 (binaryDecode 𝓛.b c)

private lemma optional_code_injective {A K : Type} {e : A → K → F} (he : e.Injective) :
    (fun o : Option A => o.elim 0 fun t (k : Option K) => k.elim 1 (e t)).Injective := by
  intro o o' h
  have h0 := congrFun h none
  cases o <;> cases o' <;> simp at h0 ⊢
  exact he (funext fun k => by simpa using congrFun h (some k))

lemma encoding_injective : (𝓛.centeredMatrixOfCode).Injective := fun _ _ h =>
  Prod.ext (funext fun k => congrFun h (.inl k)) (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma optionalNameCode_injective : (optionalNameCode (𝓛 := 𝓛)).Injective := optional_code_injective encoding_injective

def externalTagEmbedding (ν : ExtraInput ≃ Support2 𝓛) : Option ExtraInput ↪ (Bool ⊕ 𝓛.CodeBit → F) where
  toFun o k := k.elim (fun b => cond b (optionalNameCode (o.map fun o => outputNode (ν o)) none) (isPrimaryTag ν o))
    fun k => optionalNameCode (o.map fun o => outputNode (ν o)) (some k)
  inj' o o' h := Option.map_injective (outputNode_injective.comp ν.injective) (optionalNameCode_injective (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma externalTagEmbedding_none (ν : ExtraInput ≃ Support2 𝓛) : externalTagEmbedding ν none = 0 := by
  funext k
  rcases k with (_ | _) | _ <;> simp [externalTagEmbedding, optionalNameCode, isPrimaryTag]

lemma exists_internal_tag_embedding [Fintype boxTagIndex] [Fintype AuxiliaryBounds] (h : card boxTagIndex ≤ 2 ^ card AuxiliaryBounds) :
    ∃ extraEmbed : Option boxTagIndex ↪ (Option AuxiliaryBounds → F), extraEmbed none = 0 ∧ ∀ t, extraEmbed (some t) none = 1 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := boxTagIndex) (β := AuxiliaryBounds → F) (by simpa using h)
  exact ⟨⟨_, optional_code_injective e.injective⟩, rfl, fun _ => rfl⟩

def combinedTagCode {Alpha : Type} (encode3 : Option ExtraInput → Alpha → F) (extraEmbed : Option boxTagIndex → AuxiliaryBounds → F) (z : Option (ExtraInput ⊕ boxTagIndex × Bool)) :
    Alpha ⊕ AuxiliaryBounds ⊕ Unit → F :=
  Sum.elim (encode3 (z.bind Sum.getLeft?)) (Sum.elim (extraEmbed ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    indicator2 ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma combinedTagCode_injective {Alpha : Type} (encode3 : Option ExtraInput ↪ (Alpha → F)) (extraEmbed : Option boxTagIndex ↪ (AuxiliaryBounds → F)) :
    (combinedTagCode encode3 extraEmbed).Injective := by
  intro z z' h
  have h1 := encode3.injective (funext fun k => congrFun h (.inl k))
  have h2 := extraEmbed.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  rcases z with _ | _ | ⟨t, b⟩ <;> rcases z' with _ | _ | ⟨t', b'⟩ <;> simp_all [combinedTagCode, indicator_eq_one_eq_self]
  cases b <;> cases b' <;> simp_all

def internalSlotName (tg : 𝓛.GateIndex → 𝓛.BoxRow → Option (ExtraInput ⊕ boxTagIndex × Bool)) (i : RadiusVectorIndex 𝓛) : Option boxTagIndex :=
  (selectByRank (fun s : 𝓛.GateIndex × 𝓛.BoxRow => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma valid_internal_slot_enumeration [Fintype boxTagIndex] {gateCoeffs : 𝓛.GateIndex → 𝓛.WireIndex → F} {tg : 𝓛.GateIndex → 𝓛.BoxRow → Option (ExtraInput ⊕ boxTagIndex × Bool)}
    {E : (𝓛.GateInput → F) → LaurentPoly} {v : (ExtraInput → LatticeExpression (𝓛.l + 1)) → LaurentPoly} (hw : IsTaggedContraction E gateCoeffs tg v)
    (h : #{s : 𝓛.GateIndex × 𝓛.BoxRow | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.firstRadius * 2 ^ 𝓛.T) :
    IsTagAssignment tg (internalSlotName tg) := by
  have key : ∀ i t, internalSlotName tg i = some t ↔ ∃ p : 𝓛.GateIndex × 𝓛.BoxRow, tg p.1 p.2 = some (.inr (t, true)) ∧
      growthRate (fun s : 𝓛.GateIndex × 𝓛.BoxRow => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) p =
        Fintype.equivFin _ i := by
    intro i t
    simp only [internalSlotName, Option.bind_eq_some_iff, select_by_rank_eq_some_iff]
    constructor
    · rintro ⟨p, ⟨hS, hr⟩, hp⟩
      refine ⟨p, ?_, hr⟩
      rcases e : tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp_all
    · rintro ⟨p, hp, hr⟩
      exact ⟨p, ⟨by simp [hp], hr⟩, by simp [hp]⟩
  refine ⟨fun i i' t h h' => ?_, fun t => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨j, s, hs⟩ => ?_⟩⟩
  · obtain ⟨p, hp, hr⟩ := (key i t).1 h
    obtain ⟨p', hp', hr'⟩ := (key i' t).1 h'
    obtain ⟨e1, e2⟩ := tag_injective hw hp hp'
    obtain rfl : p = p' := Prod.ext e1 e2
    exact (Fintype.equivFin _).injective (Fin.ext (hr.symm.trans hr'))
  · obtain ⟨p, hp, -⟩ := (key i t).1 hi
    exact ⟨p.1, p.2, hp⟩
  · have hS : (fun s : 𝓛.GateIndex × 𝓛.BoxRow => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) (j, s) := by
      simp [hs]
    have hc : #{p : 𝓛.GateIndex × 𝓛.BoxRow | ((tg p.1 p.2).bind Sum.getRight?).map Prod.snd = some true} ≤
        card (RadiusVectorIndex 𝓛) := by
      refine le_trans (card_le_card fun p => ?_) (h.trans ?_)
      · simp only [mem_filter, mem_univ, true_and]
        rcases tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp
      · simp [RadiusVectorIndex, mul_comm]
    exact ⟨(Fintype.equivFin _).symm ⟨_, (rank_lt_card (S := fun s : 𝓛.GateIndex × 𝓛.BoxRow =>
      ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) hS).trans_le (by convert hc)⟩,
      (key _ t).2 ⟨(j, s), hs, by rw [Equiv.apply_symm_apply]⟩⟩

variable [Fintype boxTagIndex] [Fintype AuxiliaryBounds] {ν : ExtraInput ≃ Support2 𝓛} {extraEmbed : Option boxTagIndex ↪ (Option AuxiliaryBounds → F)} {TaggedIndex : (ι → F) → Prop}
  {gateCoeffs : (ι → F) → 𝓛.GateIndex → 𝓛.WireIndex → F} {tg : (ι → F) → 𝓛.GateIndex → 𝓛.BoxRow → Option (ExtraInput ⊕ boxTagIndex × Bool)}
  {E : (𝓛.GateInput → F) → LaurentPoly} {v : (ι → F) → (ExtraInput → LatticeExpression (𝓛.l + 1)) → LaurentPoly} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {vertexAtPlace : (ι → F) → RadiusVectorIndex 𝓛 → Option boxTagIndex}

lemma extend_by_internal_slot_codes (h : HasGraphOn TaggedIndex s a) (c0 : extraEmbed none = 0) (rk : 𝓛.GateIndex × 𝓛.BoxRow → (Bool ⊕ 𝓛.CodeBit) ⊕ Option AuxiliaryBounds ⊕ Unit → κ)
    (hk : ∀ x, TaggedIndex x → ∀ p k, a x (rk p k) = combinedTagCode (externalTagEmbedding ν) extraEmbed (tg x p.1 p.2) k)
    (h1 : card (𝓛.GateIndex × 𝓛.BoxRow) + card (RadiusVectorIndex 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card AuxiliaryBounds + σ + 10 ^ 5 ≤ q) :
    HasGraphOn TaggedIndex (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (RadiusVectorIndex 𝓛)) × Option AuxiliaryBounds =>
      extraEmbed (internalSlotName (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  refine h.extend_by_composition ((hasGraphSizeBound.valueAtRank (n := card (RadiusVectorIndex 𝓛)) (h1.trans h2) (fun j => rk j (.inr (.inr ())))
    fun j k => rk j (.inr (.inl k))).le (by simp only [Fintype.card_option]; nb) fun _ => rfl) fun x hx => ?_
  funext p
  have hS : (fun j => a x (rk j (.inr (.inr ()))) = 1) =
      fun s : 𝓛.GateIndex × 𝓛.BoxRow => ((tg x s.1 s.2).bind Sum.getRight?).map Prod.snd = some true := by
    funext j
    rw [hk x hx]
    exact indicator_eq_one_eq_prop _
  rw [hS, selected_value_eq_option_elim]
  simp only [internalSlotName, Equiv.apply_symm_apply, hk x hx]
  cases selectByRank (fun s : 𝓛.GateIndex × 𝓛.BoxRow => ((tg x s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) p.1 <;>
    simp [combinedTagCode, c0]

variable (hw : ∀ x, TaggedIndex x → IsTaggedContraction E (gateCoeffs x) (tg x) (v x)) (ho : ∀ x, TaggedIndex x → IsTagAssignment (tg x) (vertexAtPlace x))
  (c0 : extraEmbed none = 0) (c1 : ∀ t, extraEmbed (some t) none = 1) (isAscending : RadiusVectorIndex 𝓛 → Option AuxiliaryBounds → κ)
  (hr : ∀ x, TaggedIndex x → ∀ i k, a x (isAscending i k) = extraEmbed (vertexAtPlace x i) k)
include hw ho c0 c1 hr

lemma extend_by_source_codes (h : HasGraphOn TaggedIndex s a) (k₀ : κ)
    (rk : 𝓛.GateIndex × 𝓛.BoxRow → (Bool ⊕ 𝓛.CodeBit) ⊕ Option AuxiliaryBounds ⊕ Unit → κ)
    (hk : ∀ x, TaggedIndex x → ∀ p k, a x (rk p k) = combinedTagCode (externalTagEmbedding ν) extraEmbed (tg x p.1 p.2) k)
    (h1 : 2 * (card (𝓛.GateIndex × 𝓛.BoxRow) + card (RadiusVectorIndex 𝓛)) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card AuxiliaryBounds + 4 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : HasGraphOn TaggedIndex (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : (𝓛.GateIndex × 𝓛.BoxRow) × Option 𝓛.CodeBit =>
      optionalNameCode ((buildWiring ν (vertexAtPlace x) (gateCoeffs x) (tg x)).src p.1.1 p.1.2) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine h.extend_by_keyed_lookup (D := 𝓛.GateIndex × 𝓛.BoxRow ⊕ RadiusVectorIndex 𝓛 × Bool) (fun y j k => y (rk j k))
    (fun y d k => d.elim (fun j => Sum.elim (fun c => y (rk j (.inl c))) (fun _ => 0) k)
      fun i => Sum.elim (fun _ => 0) (Sum.elim (fun w => y (isAscending i.1 w)) fun _ => cond i.2 (y (isAscending i.1 none)) 0) k)
    (fun y d k => d.elim (fun j => y (rk j (.inl (k.elim (.inl true) .inr))))
      fun i => y (isAscending i.1 none) * optionalNameCode (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun j k => DependsOnOneCoord.coord3 _) ?_ ?_ (combinedTagCode_injective (externalTagEmbedding ν) extraEmbed) (fun x z k => optionalNameCode (z.bind (tagNode ν (vertexAtPlace x))) k)
    (fun x j => tg x j.1 j.2)
    (fun x d => d.elim (fun j => ((tg x j.1 j.2).bind Sum.getLeft?).map .inl)
      fun i => (vertexAtPlace x i.1).map fun t => .inr (t, i.2))
    (fun x hx j => funext (hk x hx j)) ?_ ?_ ?_ h2 ?_ h4 (by omega)
  · rintro (j | ⟨i, b⟩) (c | w | u)
    all_goals first | exact DependsOnOneCoord.coord3 _ | exact DependsOnOneCoord.const _ | exact (DependsOnOneCoord.coord3 (isAscending i none)).map fun v => cond b v 0
  · rintro (j | ⟨i, b⟩) k
    exacts [DependsOnOneCoord.coord3 _, (DependsOnOneCoord.coord3 _).map (· * _)]
  · rintro x hx (j | ⟨i, b⟩)
    · rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩ <;> constructor <;> funext k <;>
        rcases k with (_ | _) | _ | _ <;> simp [combinedTagCode, hk x hx, e, c0, externalTagEmbedding, optionalNameCode, tagNode_inl (ho x hx)]
    · rcases e : vertexAtPlace x i with _ | t
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [combinedTagCode, hr x hx, e, c0, optionalNameCode, externalTagEmbedding_none]
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [combinedTagCode, hr x hx, e, c1, externalTagEmbedding_none, tagNode_inr (ho x hx) e, indicator_eq_one_eq_self]
  · intro x hx j
    rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl j, by simp [e]⟩
    · exact ⟨.inl j, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (exists_slot_iff_exists_tag (ho x hx) (hw x hx) t b).2 ⟨j.1, j.2, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at h1 ⊢
    omega
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool, Fintype.card_fin, Fintype.card_unit]
    omega

lemma extend_by_cell_codes (h : HasGraphOn TaggedIndex s a) (k₀ : κ) (project2 : 𝓛.GateIndex × 𝓛.BoxRow → Option 𝓛.CodeBit → κ)
    (hs : ∀ x, TaggedIndex x → ∀ p k, a x (project2 p k) = optionalNameCode ((buildWiring ν (vertexAtPlace x) (gateCoeffs x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.IsPlaneNorm + card (𝓛.GateIndex × 𝓛.BoxRow) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : HasGraphOn TaggedIndex (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.IsPlaneNorm × Option (Fin 𝓛.b) =>
      optionalCellCode ((buildWiring ν (vertexAtPlace x) (gateCoeffs x) (tg x)).layerOf p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.extend_by_keyed_lookup (Q := 𝓛.IsPlaneNorm) (D := Option (𝓛.GateIndex × 𝓛.BoxRow))
    (fun y n k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (isAscending (n.1, r.1) none)) fun _ => 1) * optionalNameCode (some n) k)
    (fun y d k => d.elim 0 fun p => y (project2 p k)) (fun y d k => d.elim 0 fun p => y (project2 p none) * optionalCellCode (some p.1.2.1) k)
    ?_ ?_ ?_ optionalNameCode_injective (fun x z k => optionalCellCode (z.bind (buildWiring ν (vertexAtPlace x) (gateCoeffs x) (tg x)).layerOf) k)
    (fun x n => if nodeTag ν (vertexAtPlace x) n = none then none else some n)
    (fun x d => d.bind fun p => (buildWiring ν (vertexAtPlace x) (gateCoeffs x) (tg x)).src p.1 p.2) ?_ ?_ ?_ ?_ h2 ?_ h4
    (by omega)).le le_rfl ?_
  · rintro ⟨g, q | ⟨r, b⟩ | c⟩ k
    all_goals first | exact DependsOnOneCoord.const _ | exact (DependsOnOneCoord.coord3 (isAscending (g, r) none)).map (· * _)
  · rintro (_ | p) k
    exacts [DependsOnOneCoord.const _, DependsOnOneCoord.coord3 _]
  · rintro (_ | p) k
    exacts [DependsOnOneCoord.const _, (DependsOnOneCoord.coord3 (project2 p none)).map (· * _)]
  · rintro x hx ⟨g, q | ⟨r, b⟩ | c⟩
    · simp [nodeTag]
    · funext k
      rcases e : vertexAtPlace x (g, r) with _ | t <;> simp [nodeTag, hr x hx, e, c0, c1, optionalNameCode]
    · simp [nodeTag]
  · rintro x hx (_ | p)
    · constructor <;> funext k <;> simp [optionalNameCode, optionalCellCode]
    · refine ⟨funext (hs x hx p), funext fun k => ?_⟩
      rcases e : (buildWiring ν (vertexAtPlace x) (gateCoeffs x) (tg x)).src p.1 p.2 with _ | n
      · simp [hs x hx, e, optionalNameCode, optionalCellCode]
      · simp [hs x hx, e, optionalNameCode, optionalCellCode, layer_of_src_eq_some (ho x hx) (hw x hx) e]
  · intro x hx n
    by_cases hn : nodeTag ν (vertexAtPlace x) n = none
    · exact ⟨none, by simp [hn]⟩
    · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
      obtain ⟨j, s, hj⟩ := exists_tag_of_nodeTag (ho x hx) (hw x hx) hz
      exact ⟨some (j, s), by simp [hn, (buildWiring_src_eq_some_iff (ho x hx)).2 ⟨z, hj, hz⟩]⟩
  · simp only [Fintype.card_option]
    omega
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  · intro x hx
    funext p
    rcases p with k | ⟨n, k⟩
    · rfl
    · by_cases hn : nodeTag ν (vertexAtPlace x) n = none
      · simp [hn, (layer_eq_none_iff (ho x hx) (hw x hx)).2 hn]
      · simp [hn]

omit ho isAscending hr in
theorem control (hF : hasGraphSizeBound s fun x => encodeNetwork (externalTagEmbedding ν) extraEmbed (gateCoeffs x) (tg x))
    (hc : ∀ x, TaggedIndex x → #{p : 𝓛.GateIndex × 𝓛.BoxRow | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.firstRadius * 2 ^ 𝓛.T)
    (h1 : LayoutSizeBound 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card AuxiliaryBounds + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    HasGraphOn TaggedIndex (s + N * q ^ 100) fun x (y : BinaryVector 𝓛.T × Option _) =>
      y.2.elim 1 ((buildWiring ν (internalSlotName (tg x)) (gateCoeffs x) (tg x)).wiringCode y.1) := by
  have hs := h1.card_gate_row_add_card_le
  have hn := h1.card_planeNorm_succ_le_two_mul
  have ho : ∀ x, TaggedIndex x → IsTagAssignment (tg x) (internalSlotName (tg x)) := fun x hx => valid_internal_slot_enumeration (hw x hx) (hc x hx)
  have h0 := hF.on.extend_by_composition (TaggedIndex := TaggedIndex) (hasGraphSizeBound.graph_size_of_finite_lookup (Empty.elim : Empty → _) fun _ => (1 : F))
    (g := fun _ (_ : Unit) => 1) fun _ _ => rfl
  have hA := extend_by_internal_slot_codes (ν := ν) (N := 3 * N) (q := q) (σ := σ) h0 c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have hB := extend_by_source_codes (N := 3 * N) (q := q) (σ := σ) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) hA (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have hC := extend_by_cell_codes (N := 3 * N) (q := q) (σ := σ) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) hB (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (hC.proj fun y => y.2.elim (.inl (.inl (.inl (.inr ())))) fun k => k.elim
    (fun k => k.2.elim (fun l => .inl (.inl (.inl (.inl ((y.1, k.1), .inl l)))))
      fun z => .inl (.inr (((y.1, k.1), z.1), z.2)))
    fun k => .inr ((y.1, k.1), k.2)).le (h1.total_layout_size_le (by omega)) fun x _ => ?_
  funext ⟨g, o⟩
  rcases o with _ | ⟨⟨c, w⟩, l | ⟨sl, tail6⟩⟩ | ⟨u, codeLength⟩ <;> try rfl
  · rcases e : (buildWiring ν (internalSlotName (tg x)) (gateCoeffs x) (tg x)).src (g, c, w) sl with _ | n <;>
      simp [Wiring.wiringCode, optionalNameCode, e]
  · rcases e : (buildWiring ν (internalSlotName (tg x)) (gateCoeffs x) (tg x)).layerOf (g, u) with _ | n <;> simp [Wiring.wiringCode, optionalCellCode, e]

end LayoutEncoding
end
end AuxiliaryTheory.SignedSumProduct
