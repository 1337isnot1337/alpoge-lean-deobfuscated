/- Reading edition
Characterizes boundary ports through routing and layer assignments, proving that each
represented node has exactly one port on each side.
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
set_option linter.unusedVariables false
noncomputable section

lemma pairing_iff_selected_values {J N T V : Type} (nm : J → Option N) (ignoreExtra : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {isAscending : J → F} {tg : J → T} {valueMap3 : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → isAscending i = indicator2 (ignoreExtra i))
    (hTagSpec : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (ignoreExtra i ↔ ignoreExtra k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (ignoreExtra k ↔ ¬ ignoreExtra i))
    (hValEq14 : ∀ i n, nm i = some n → ¬ ignoreExtra i → valueMap3 i = val n) :
    TaggedPairing ac isAscending tg valueMap3 ↔ ∀ i n, nm i = some n → ignoreExtra i → valueMap3 i = val n := by
  have hTagEqIff : ∀ i k n m, nm i = some n → nm k = some m → (tg i = tg k ↔ n = m) := fun i k n m hi hk => by
    rw [hTagSpec i n hi, hTagSpec k m hk, hcd.eq_iff]
  constructor
  · intro h i n hi hl
    obtain ⟨j, hj, ht, hr, hWitness, -⟩ := h i ((hac i).2 (by simp [hi]))
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac j).1 hj)
    obtain rfl := (hTagEqIff i j n m hi hm).1 ht
    rw [hWitness, hValEq14 j n hm]
    intro hlj
    exact hr (by rw [hro i n hi, hro j n hm, bool_indicator_of_true hl, bool_indicator_of_true hlj])
  · intro h i hi
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 hi)
    have hWitness : ∀ k, nm k = some n → valueMap3 k = val n := fun k hk => by
      by_cases hl : ignoreExtra k
      · exact h k n hk hl
      · exact hValEq14 k n hk hl
    obtain ⟨j, hj, hlj⟩ := hex i n hn
    refine ⟨j, (hac j).2 (by simp [hj]), (hTagEqIff i j n n hn hj).2 rfl, ?_, by rw [hWitness i hn, hWitness j hj], ?_⟩
    · rw [hro i n hn, hro j n hj]
      by_cases hl : ignoreExtra i
      · rw [bool_indicator_of_true hl, bool_indicator_of_false (fun h' => hlj.1 h' hl)]; exact one_ne_zero
      · rw [bool_indicator_of_false hl, bool_indicator_of_true (hlj.2 hl)]; exact zero_ne_one
    · intro k hk ht
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
      obtain rfl := (hTagEqIff i k n m hn hm).1 ht
      by_cases e : ignoreExtra k ↔ ignoreExtra i
      · exact .inl (huniq k i n hm hn e)
      · exact .inr (huniq k j n hm hj (by tauto))

lemma masked_pushforward_at_image {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    maskedPushforward (fun _ => 1) ν v (ν j) = v j := by
  simp [maskedPushforward, hν.eq_iff, sum_indicator_eq_mul_right]

lemma LayeredLayout.nameCode_injective (𝓛 : LayeredLayout) : 𝓛.centeredMatrixOfCode.Injective := by
  intro n m h
  have h1 : n.1 = m.1 := funext fun t => congrFun h (.inl t)
  have h2 : 𝓛.cn n.2 = 𝓛.cn m.2 := funext fun t => congrFun h (.inr t)
  exact Prod.ext h1 (𝓛.cn.injective h2)

namespace Wiring
variable {𝓛 : LayeredLayout} {p : Wiring 𝓛}

lemma cell_eq_some_iff_exists_source (hp : p.withinBounds) {n : 𝓛.IsPlaneNorm} {c : Fin (𝓛.H + 1)} :
    p.layerOf n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold layerOf
  constructor
  · split_ifs with h
    · intro e
      obtain rfl := Option.some_inj.1 e
      exact ⟨_, _, _, h.choose_spec⟩
    · simp
  · rintro ⟨g, k, s, hs⟩
    have h : ∃ s : 𝓛.GateIndex × 𝓛.BoxRow, p.src s.1 s.2 = some n := ⟨((g, c, k), s), hs⟩
    simp only [h, ↓reduceDIte, (hp.1 n _ _ _ _ h.choose_spec hs).1]

lemma binaryEncode_cellCode_eq_iff (hp : p.withinBounds) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : BinaryVector 𝓛.T × 𝓛.Cell2) (c : Fin (𝓛.H + 1)) :
    binaryEncode (p.change_support_weight_bound o) = c ↔ p.layerOf (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  simp only [change_support_weight_bound, hd, Option.elim]
  rw [binaryEncode_binaryDecode (lt_of_lt_of_le d.2 hb), Fin.val_inj, Option.some_inj]

structure IsInjectiveLayerRouting (p : Wiring 𝓛) : Prop where
  inj : (𝓛.ψ p.change_support_weight_bound).Injective
  cell : ∀ o g q, 𝓛.ψ p.change_support_weight_bound o = (g, .inl q) → p.layerOf (o.1, .inl o.2) = some q.1

lemma valid_routing_of_withinBounds (hp : p.withinBounds) (hψ : 𝓛.IsGoodHash) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.IsInjectiveLayerRouting := by
  have h := hψ p.change_support_weight_bound (fun γ => by
      convert hp.2.2.2.2 γ using 2
      ext o
      simp [binaryEncode_cellCode_eq_iff hp hb])
    fun o => by
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
      rw [(binaryEncode_cellCode_eq_iff hp hb o d).2 hd]
      exact d.2
  exact ⟨h.1, fun o g q hq => (binaryEncode_cellCode_eq_iff hp hb o q.1).1 (h.2 o g q hq)⟩

variable {c : Fin (𝓛.H + 1)} {g : BinaryVector 𝓛.T} {n : 𝓛.IsPlaneNorm}

lemma occurrence_source {s : 𝓛.BlockIndex × 𝓛.BoxRow} : p.nodeTag c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma cell_slot_occurrence_iff (hψ : p.IsInjectiveLayerRouting) {q : Fin 𝓛.π} : p.nodeTag c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.change_support_weight_bound o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [nodeTag, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      rw [hψ.inj (h.choose_spec.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, -⟩
    exact h ⟨o, ho⟩

lemma overflow_slot_occurrence_iff (hψ : p.IsInjectiveLayerRouting) {r : Fin 𝓛.baseScale2} : p.nodeTag c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.change_support_weight_bound o = (g, .inr r) ∧ p.layerOf (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [nodeTag, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec.1, h.choose_spec.2, rfl⟩
    · rintro ⟨o, ho, -, rfl⟩
      rw [hψ.inj (h.choose_spec.1.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, hc, -⟩
    exact h ⟨o, ho, hc⟩

lemma local_slot_occurrence_iff {u : Fin 𝓛.firstRadius × Bool ⊕ Fin 𝓛.layoutScale} : p.nodeTag c g (.inr (.inr (.inr u))) = some n ↔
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
  · obtain ⟨g, _ | q | r | u⟩ := i
    · simp at hi
    · rw [cell_slot_occurrence_iff hψ]
      rintro ⟨o, ho, rfl⟩
      exact ⟨by simp [nodePort, ho], hψ.cell o g (c, q) ho⟩
    · rw [overflow_slot_occurrence_iff hψ]
      rintro ⟨o, ho, hc, rfl⟩
      exact ⟨by simp [nodePort, ho], hc⟩
    · rw [local_slot_occurrence_iff]
      rintro ⟨hc, rfl⟩
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, w | u⟩ := n
    · rcases hk : 𝓛.ψ p.change_support_weight_bound (g, w) with ⟨g', ⟨d, q⟩ | r⟩
      · obtain rfl : d = c := Option.some_inj.1 ((hψ.cell _ _ _ hk).symm.trans hc)
        simp only [nodePort, Sum.elim_inl, hk, Sum.map_inl]
        exact (cell_slot_occurrence_iff hψ).2 ⟨(g, w), hk, rfl⟩
      · simp only [nodePort, Sum.elim_inl, hk, Sum.map_inr]
        exact (overflow_slot_occurrence_iff hψ).2 ⟨(g, w), hk, hc, rfl⟩
    · exact local_slot_occurrence_iff.2 ⟨hc, rfl⟩

lemma occurrence_unique_on_side (hp : p.withinBounds) (hψ : p.IsInjectiveLayerRouting) (i k : BinaryVector 𝓛.T × 𝓛.PortIndex) (hi : p.nodeTag c i.1 i.2 = some n)
    (hk : p.nodeTag c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · obtain ⟨g', s' | _⟩ := k
      · obtain ⟨h1, h2⟩ := hp.1 n _ _ _ _ hi hk
        have hg : g = g' := congrArg Prod.fst h1
        have hs : s = s' := Prod.ext (congrArg (fun x => x.2.2) h1) h2
        subst hg hs
        rfl
      · simp at e
    · simp at h
  · rw [((boundary_occurrence_iff hψ h).1 hi).1, ((boundary_occurrence_iff hψ ((not_congr e).1 h)).1 hk).1]

lemma exists_opposite_occurrence (hp : p.withinBounds) (hψ : p.IsInjectiveLayerRouting) (i : BinaryVector 𝓛.T × 𝓛.PortIndex) (hi : p.nodeTag c i.1 i.2 = some n) :
    ∃ k : BinaryVector 𝓛.T × 𝓛.PortIndex, p.nodeTag c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · have hc := (cell_eq_some_iff_exists_source hp).2 ⟨g, s.1, s.2, hi⟩
      exact ⟨p.nodePort n, (boundary_occurrence_iff hψ boundaryTarget_not_left).2 ⟨rfl, hc⟩, by simp [boundaryTarget_not_left]⟩
    · simp at h
  · obtain ⟨g, k, s, hs⟩ := (cell_eq_some_iff_exists_source hp).1 ((boundary_occurrence_iff hψ h).1 hi).2
    exact ⟨(g, .inl (k, s)), hs, by simp [h]⟩
end Wiring

end
end AuxiliaryTheory.SignedSumProduct
