/- Reading edition
Characterizes source and boundary occurrences of each assigned name and proves uniqueness
on each side and existence of a matching occurrence on the opposite side.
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
set_option linter.unusedVariables false
noncomputable section

lemma pairing_iff_selected_values {J N T V : Type} (nm : J → Option N) (ignoreExtra : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {isAscending : J → F} {tg : J → T} {evalCoeffs : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → isAscending i = indicator2 (ignoreExtra i))
    (hTagSpec : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (ignoreExtra i ↔ ignoreExtra k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (ignoreExtra k ↔ ¬ ignoreExtra i))
    (hVal2 : ∀ i n, nm i = some n → ¬ ignoreExtra i → evalCoeffs i = val n) :
    TaggedPairing ac isAscending tg evalCoeffs ↔ ∀ i n, nm i = some n → ignoreExtra i → evalCoeffs i = val n := by
  have hNameTransfer : ∀ i k n, nm i = some n → ac k → tg i = tg k → nm k = some n := fun i k n hi hk e => by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
    rw [hTagSpec i n hi, hTagSpec k m hm] at e
    rw [hm, hcd e]
  have act : ∀ i n, nm i = some n → ac i := fun i n hi => (hac i).2 (by simp [hi])
  constructor
  · intro h i n hi li
    obtain ⟨j, hjActive, e, r, v, -⟩ := h i (act i n hi)
    have hj := hNameTransfer i j n hi hjActive e
    rw [hro i n hi, hro j n hj] at r
    exact v.trans (hVal2 j n hj fun hLabel => r (bool_indicator_congr (iff_of_true li hLabel)))
  · intro h i hiActive
    have all : ∀ k n, nm k = some n → evalCoeffs k = val n := fun k n hk => by
      by_cases hIgnore : ignoreExtra k
      exacts [h k n hk hIgnore, hVal2 k n hk hIgnore]
    obtain ⟨n, hi⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 hiActive)
    obtain ⟨j, hj, hLabel⟩ := hex i n hi
    refine ⟨j, act j n hj, by rw [hTagSpec i n hi, hTagSpec j n hj], ?_, by rw [all i n hi, all j n hj], fun k hkActive e => ?_⟩
    · rw [hro i n hi, hro j n hj]
      by_cases li : ignoreExtra i <;> simp [hLabel, li]
    · have hk := hNameTransfer i k n hi hkActive e
      by_cases hIgnore : ignoreExtra k ↔ ignoreExtra i
      · exact .inl (huniq k i n hk hi hIgnore)
      · exact .inr (huniq k j n hk hj (by tauto))

lemma masked_pushforward_at_image {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    maskedPushforward (fun _ => 1) ν v (ν j) = v j := by
  simp only [maskedPushforward, true_and, hν.eq_iff, sum_indicator_eq_mul_right]

lemma LayeredLayout.nameCode_injective (𝓛 : LayeredLayout) : 𝓛.centeredMatrixOfCode.Injective := fun n m h =>
  Prod.ext (funext fun t => congrFun h (.inl t)) (𝓛.cn.injective (funext fun t => congrFun h (.inr t)))

namespace Wiring
variable {𝓛 : LayeredLayout} {p : Wiring 𝓛}

lemma cell_eq_some_iff_exists_source (hp : p.withinBounds) {n : 𝓛.IsPlaneNorm} {c : Fin (𝓛.H + 1)} :
    p.layerOf n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold layerOf
  constructor
  · intro h
    split_ifs at h with hn
    obtain rfl := Option.some.inj h
    exact ⟨_, _, _, hn.choose_spec⟩
  · rintro ⟨g, k, s, h⟩
    have hn : ∃ s : 𝓛.GateIndex × 𝓛.BoxRow, p.src s.1 s.2 = some n := ⟨((g, c, k), s), h⟩
    rw [dite_eq_left hn, (hp.1 n _ _ _ _ hn.choose_spec h).1]

lemma binaryEncode_cellCode_eq_iff (hp : p.withinBounds) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : BinaryVector 𝓛.T × 𝓛.Cell2) (c : Fin (𝓛.H + 1)) :
    binaryEncode (p.change_support_weight_bound o) = c ↔ p.layerOf (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [change_support_weight_bound, hd, Option.elim_some, binaryEncode_binaryDecode (d.2.trans_le hb), Option.some_inj, Fin.val_inj]

structure IsInjectiveLayerRouting (p : Wiring 𝓛) : Prop where
  inj : (𝓛.ψ p.change_support_weight_bound).Injective
  cell : ∀ o g q, 𝓛.ψ p.change_support_weight_bound o = (g, .inl q) → p.layerOf (o.1, .inl o.2) = some q.1

lemma valid_routing_of_withinBounds (hp : p.withinBounds) (hψ : 𝓛.IsGoodHash) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.IsInjectiveLayerRouting := by
  obtain ⟨h1, h2⟩ := hψ p.change_support_weight_bound (fun c => by simpa only [binaryEncode_cellCode_eq_iff hp hb] using hp.2.2.2.2 c) fun o => by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
    rw [(binaryEncode_cellCode_eq_iff hp hb o d).2 hd]
    exact d.2
  exact ⟨h1, fun o g q h => (binaryEncode_cellCode_eq_iff hp hb o q.1).1 (h2 o g q h)⟩

variable {c : Fin (𝓛.H + 1)} {g : BinaryVector 𝓛.T} {n : 𝓛.IsPlaneNorm}

lemma occurrence_source {s : 𝓛.BlockIndex × 𝓛.BoxRow} : p.nodeTag c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma cell_slot_occurrence_iff (hψ : p.IsInjectiveLayerRouting) {q : Fin 𝓛.π} : p.nodeTag c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.change_support_weight_bound o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [nodeTag, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec, Option.some.inj e⟩, fun ⟨o, ho, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, _⟩ => h ⟨o, ho⟩

lemma overflow_slot_occurrence_iff (hψ : p.IsInjectiveLayerRouting) {r : Fin 𝓛.inWidth} : p.nodeTag c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.change_support_weight_bound o = (g, .inr r) ∧ p.layerOf (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [nodeTag, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec.1, h.choose_spec.2, Option.some.inj e⟩, fun ⟨o, ho, _, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.1.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, hc, _⟩ => h ⟨o, ho, hc⟩

lemma local_slot_occurrence_iff {u : Fin 𝓛.firstRadius × Bool ⊕ Fin 𝓛.auxWidth} : p.nodeTag c g (.inr (.inr (.inr u))) = some n ↔
    p.layerOf (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp only [nodeTag, Sum.elim_inr]
  split_ifs with h <;> simp [h]

def nodePort (p : Wiring 𝓛) (n : 𝓛.IsPlaneNorm) : BinaryVector 𝓛.T × 𝓛.PortIndex :=
  n.2.elim (fun q => ((𝓛.ψ p.change_support_weight_bound (n.1, q)).1, .inr ((𝓛.ψ p.change_support_weight_bound (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))

lemma boundaryTarget_not_left : ¬ (p.nodePort n).2.isLeft := by
  obtain ⟨g, q | u⟩ := n <;> simp [nodePort]

lemma boundary_occurrence_iff (hψ : p.IsInjectiveLayerRouting) {i : BinaryVector 𝓛.T × 𝓛.PortIndex} (hi : ¬ i.2.isLeft) :
    p.nodeTag c i.1 i.2 = some n ↔ i = p.nodePort n ∧ p.layerOf n = some c := by
  constructor
  · obtain ⟨g, s | q | r | u⟩ := i
    · simp at hi
    · intro h
      obtain ⟨o, ho, rfl⟩ := (cell_slot_occurrence_iff hψ).1 h
      exact ⟨by simp [nodePort, ho], hψ.cell o g _ ho⟩
    · intro h
      obtain ⟨o, ho, hc, rfl⟩ := (overflow_slot_occurrence_iff hψ).1 h
      exact ⟨by simp [nodePort, ho], hc⟩
    · intro h
      obtain ⟨hc, rfl⟩ := local_slot_occurrence_iff.1 h
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, q | u⟩ := n
    · rcases ho : 𝓛.ψ p.change_support_weight_bound (g, q) with ⟨g', ⟨d, q'⟩ | r⟩ <;> simp only [nodePort, Sum.elim_inl, ho]
      · obtain rfl : d = c := Option.some.inj ((hψ.cell _ _ _ ho).symm.trans hc)
        exact (cell_slot_occurrence_iff hψ).2 ⟨_, ho, rfl⟩
      · exact (overflow_slot_occurrence_iff hψ).2 ⟨_, ho, hc, rfl⟩
    · exact local_slot_occurrence_iff.2 ⟨hc, rfl⟩

lemma occurrence_unique_on_side (hp : p.withinBounds) (hψ : p.IsInjectiveLayerRouting) (i k : BinaryVector 𝓛.T × 𝓛.PortIndex) (hi : p.nodeTag c i.1 i.2 = some n)
    (hk : p.nodeTag c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    obtain ⟨g', s' | u⟩ := k
    swap; · simp at e
    obtain ⟨e1, e2⟩ := hp.1 n _ _ _ _ hi hk
    simp only [Prod.mk.injEq, true_and] at e1
    exact Prod.ext e1.1 (congrArg Sum.inl (Prod.ext e1.2 e2))
  · exact ((boundary_occurrence_iff hψ li).1 hi).1.trans ((boundary_occurrence_iff hψ (mt e.2 li)).1 hk).1.symm

lemma exists_opposite_occurrence (hp : p.withinBounds) (hψ : p.IsInjectiveLayerRouting) (i : BinaryVector 𝓛.T × 𝓛.PortIndex) (hi : p.nodeTag c i.1 i.2 = some n) :
    ∃ k : BinaryVector 𝓛.T × 𝓛.PortIndex, p.nodeTag c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    refine ⟨p.nodePort n, (boundary_occurrence_iff hψ boundaryTarget_not_left).2 ⟨rfl, (cell_eq_some_iff_exists_source hp).2 ⟨_, _, _, hi⟩⟩, ?_⟩
    exact iff_of_false boundaryTarget_not_left (not_not.2 li)
  · obtain ⟨g, k, s, h⟩ := (cell_eq_some_iff_exists_source hp).1 ((boundary_occurrence_iff hψ li).1 hi).2
    exact ⟨(g, .inl (k, s)), h, iff_of_true rfl li⟩
end Wiring

end
end AuxiliaryTheory.SignedSumProduct
