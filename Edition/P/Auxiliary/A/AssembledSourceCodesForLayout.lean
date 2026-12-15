/- Reading edition
Defines source slots, raw records, local and assembled source codes, affine compatibility
and stage record updates for a layered layout, and proves grid contraction values are
compatible with node tags.
-/

module
public import P.Auxiliary.L.LayeredLayoutAndWiringsPart2
public import P.Auxiliary.F.FamilySizeWithAdviceClosure
public import P.Auxiliary.W.WiringBoundaryPortPairing

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section

lemma pushforward_eq_zero_of_no_preimage {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    maskedPushforward (fun _ => 1) ν v p = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [bool_indicator_of_false fun hj => h ⟨j, hj.2⟩, zero_mul]

namespace LayeredLayout
variable (𝓛 : LayeredLayout)
abbrev SourceSlot := 𝓛.Cell2 ⊕ Fin 𝓛.firstRadius × Bool ⊕ Fin 𝓛.layoutScale
abbrev RawRecordIndex := (Fin (𝓛.H + 1) × 𝓛.BlockIndex) × (𝓛.WireIndex ⊕ 𝓛.BoxRow × Option 𝓛.CodeBit) ⊕ 𝓛.SourceSlot × Option (Fin 𝓛.b)
abbrev SourceCodeIndex := Option (Fin 𝓛.b) ⊕ 𝓛.CodeBit
abbrev CellCodeIndex := (𝓛.Cell2 ⊕ Fin 𝓛.baseScale2) × 𝓛.SourceCodeIndex

def slotSourceCode (rw : 𝓛.RawRecordIndex → F) (ad : BinaryVector 𝓛.T) (u : 𝓛.SourceSlot) : 𝓛.SourceCodeIndex → F :=
  Sum.elim (fun o => rw (.inr (u, o))) (𝓛.centeredMatrixOfCode (ad, u))
def localSourceCode (c : Fin (𝓛.H + 1)) (rw : 𝓛.RawRecordIndex → F) (s : 𝓛.BlockIndex × 𝓛.BoxRow) : 𝓛.SourceCodeIndex → F :=
  Sum.elim (fun o => o.elim (rw (.inl ((c, s.1), .inr (s.2, none)))) (binaryDecode 𝓛.b c))
    fun k => rw (.inl ((c, s.1), .inr (s.2, some k)))
def assembledSourceCode (c : Fin (𝓛.H + 1)) (rw : 𝓛.RawRecordIndex → F) (ad : BinaryVector 𝓛.T) (ar : 𝓛.CellCodeIndex → F) : 𝓛.PortIndex → 𝓛.SourceCodeIndex → F :=
  Sum.elim (𝓛.localSourceCode c rw) (Sum.elim (fun q k => ar (.inl (c, q), k))
    (Sum.elim (fun r k => ar (.inr r, k)) fun u => 𝓛.slotSourceCode rw ad (.inr u)))
def GroupAction2 (c : Fin (𝓛.H + 1)) (d : 𝓛.SourceCodeIndex → F) : Prop := d (.inl none) = 1 ∧ (fun t => d (.inl (some t))) = binaryDecode 𝓛.b c
def EncodesOptionalNode (c : Fin (𝓛.H + 1)) (d : 𝓛.SourceCodeIndex → F) (n : Option 𝓛.IsPlaneNorm) : Prop :=
  (𝓛.GroupAction2 c d ↔ n ≠ none) ∧ ∀ m, n = some m → ∀ k, d (.inr k) = 𝓛.centeredMatrixOfCode m k
def stageRecordUpdate (c : Fin (𝓛.H + 1)) (rw : 𝓛.RawRecordIndex → F) (d : 𝓛.PortIndex → 𝓛.SourceCodeIndex → F) (y : 𝓛.GateVarIndex → F) : 𝓛.GateVarIndex → F :=
  Sum.elim (fun k => rw (.inl ((c, k.1), .inl k.2))) fun k => k.2.elim
    (fun a => cond a (indicator2 (𝓛.GroupAction2 c (d k.1))) (indicator2 k.1.isLeft * y (.inr (k.1, .inl true))))
    fun t => y (.inr (k.1, .inl true)) * d k.1 (.inr t)
end LayeredLayout

namespace Wiring
variable {𝓛 : LayeredLayout} (p : Wiring 𝓛)

def pushforwardCellCode (g : BinaryVector 𝓛.T) (k : 𝓛.CellCodeIndex) : F :=
  maskedPushforward (fun _ => 1) (𝓛.ψ p.change_support_weight_bound) (fun o => 𝓛.slotSourceCode (p.wiringCode o.1) o.1 (.inl o.2) k.2) (g, k.1)

lemma fixed_point_iff_stage_record {c : Fin (𝓛.H + 1)} {g : BinaryVector 𝓛.T} {d : 𝓛.PortIndex → 𝓛.SourceCodeIndex → F}
    (h : ∀ i, 𝓛.EncodesOptionalNode c (d i) (p.nodeTag c g i)) (y : 𝓛.GateVarIndex → F) :
    (∀ k, y k = 𝓛.stageRecordUpdate c (p.wiringCode g) d y k) ↔ ∀ k, y k = p.layerGateVars c g k := by
  have key : ∀ y : 𝓛.GateVarIndex → F, (∀ i, y (.inr (i, .inl true)) = p.layerGateVars c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.stageRecordUpdate c (p.wiringCode g) d y k = p.layerGateVars c g k := by
    intro y hy k
    rcases k with k | ⟨i, a | t⟩
    · rfl
    · have e := hy i
      simp only [Wiring.layerGateVars, Sum.elim_inr, Sum.elim_inl, true_or, and_true] at e
      cases a
      · simp only [LayeredLayout.stageRecordUpdate, Wiring.layerGateVars, Sum.elim_inr, Sum.elim_inl, Bool.cond_false, e, indicator_mul]
        exact bool_indicator_congr (by simp [and_comm])
      · simp only [LayeredLayout.stageRecordUpdate, Wiring.layerGateVars, Sum.elim_inr, Sum.elim_inl, Bool.cond_true]
        exact bool_indicator_congr (by simpa using (h i).1)
    · have e := hy i
      simp only [Wiring.layerGateVars, Sum.elim_inr, Sum.elim_inl, true_or, and_true] at e
      simp only [LayeredLayout.stageRecordUpdate, Wiring.layerGateVars, Sum.elim_inr, e]
      rcases hi : p.nodeTag c g i with _ | m
      · simp [bool_indicator_of_false]
      · simp [bool_indicator_of_true, (h i).2 m hi]
  constructor
  · intro hy
    have hy' : ∀ i, y (.inr (i, .inl true)) = p.layerGateVars c g (.inr (i, .inl true)) := fun i => by
      rw [hy]
      simp only [LayeredLayout.stageRecordUpdate, Wiring.layerGateVars, Sum.elim_inr, Sum.elim_inl, Bool.cond_true, true_or, and_true]
      exact bool_indicator_congr (h i).1
    exact fun k => (hy k).trans (key y hy' k)
  · intro hy k
    rw [key y (fun i => hy _) k, hy]

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma encode_stage_bits (c : Fin (𝓛.H + 1)) : binaryEncode (binaryDecode 𝓛.b c) = c :=
  binaryEncode_binaryDecode (c.2.trans_le hb)

lemma slot_code_active_iff (c : Fin (𝓛.H + 1)) (g : BinaryVector 𝓛.T) (u : 𝓛.SourceSlot) :
    𝓛.GroupAction2 c (𝓛.slotSourceCode (p.wiringCode g) g u) ↔ p.layerOf (g, u) = some c := by
  unfold LayeredLayout.GroupAction2 LayeredLayout.slotSourceCode
  rcases e : p.layerOf (g, u) with _ | c'
  · simp [Wiring.wiringCode, e]
  · simp only [Wiring.wiringCode, e, Sum.elim_inr, Sum.elim_inl, Option.elim, true_and, Option.some.injEq]
    constructor
    · intro h
      have := congrArg binaryEncode h
      rw [encode_stage_bits hb, encode_stage_bits hb] at this
      exact Fin.ext this
    · rintro rfl
      rfl

variable {p} (ok : p.withinBounds)
include ok

omit hb in
lemma raw_record_stage_bit (g : BinaryVector 𝓛.T) (q : 𝓛.Cell2) (t : Fin 𝓛.b) : p.wiringCode g (.inr (.inl q, some t)) = p.change_support_weight_bound (g, q) t := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (ok.2.1 g q)
  simp [Wiring.wiringCode, Wiring.change_support_weight_bound, hc]

lemma stage_fiber_card_le (c : Fin (𝓛.H + 1)) : #{o | binaryEncode (p.change_support_weight_bound o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [binaryEncode_cellCode_eq_iff ok hb] using ok.2.2.2.2 c
lemma encoded_stage_lt (o : BinaryVector 𝓛.T × 𝓛.Cell2) : binaryEncode (p.change_support_weight_bound o) < 𝓛.H + 1 := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (ok.2.1 o.1 o.2)
  rw [(binaryEncode_cellCode_eq_iff ok hb o c).2 hc]
  exact c.2

variable (hψ : 𝓛.IsGoodHash)
include hψ

lemma routed_code_compatible (c : Fin (𝓛.H + 1)) (g : BinaryVector 𝓛.T) (a : 𝓛.Cell2 ⊕ Fin 𝓛.baseScale2) {S : BinaryVector 𝓛.T × 𝓛.Cell2 → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.change_support_weight_bound o = (g, a) ∧ p.layerOf (o.1, .inl o.2) = some c) :
    𝓛.EncodesOptionalNode c (fun k => p.pushforwardCellCode g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (valid_routing_of_withinBounds ok hψ hb).inj
  have hrec : ∀ o, 𝓛.ψ p.change_support_weight_bound o = (g, a) →
      (fun k => p.pushforwardCellCode g (a, k)) = 𝓛.slotSourceCode (p.wiringCode o.1) o.1 (.inl o.2) := fun o ho => by
    funext k
    simp only [Wiring.pushforwardCellCode, ← ho, masked_pushforward_at_image inj]
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := (hS _).1 hex.choose_spec
    rw [hrec _ h1]
    refine ⟨by simpa using (slot_code_active_iff p hb c _ _).2 h2, ?_⟩
    rintro m ⟨⟩ k
    rfl
  · refine ⟨⟨fun hA => ?_, fun h => absurd rfl h⟩, fun m h => nomatch h⟩
    by_cases CanMatch : ∃ o, 𝓛.ψ p.change_support_weight_bound o = (g, a)
    · obtain ⟨o, ho⟩ := CanMatch
      rw [hrec o ho, slot_code_active_iff p hb] at hA
      exact (hex ⟨o, (hS o).2 ⟨ho, hA⟩⟩).elim
    · have := hA.1
      simp only [Wiring.pushforwardCellCode, pushforward_eq_zero_of_no_preimage _ CanMatch] at this
      exact (zero_ne_one this).elim

lemma assembled_code_compatible (c : Fin (𝓛.H + 1)) (g : BinaryVector 𝓛.T) (i : 𝓛.PortIndex) :
    𝓛.EncodesOptionalNode c (𝓛.assembledSourceCode c (p.wiringCode g) g (p.pushforwardCellCode g) i) (p.nodeTag c g i) := by
  rcases i with s | q | r | u
  · rcases hs : p.src (g, c, s.1) s.2 with _ | n
    · simp [LayeredLayout.EncodesOptionalNode, LayeredLayout.GroupAction2, LayeredLayout.assembledSourceCode, LayeredLayout.localSourceCode, Wiring.wiringCode, Wiring.nodeTag, hs]
    · simp [LayeredLayout.EncodesOptionalNode, LayeredLayout.GroupAction2, LayeredLayout.assembledSourceCode, LayeredLayout.localSourceCode, Wiring.wiringCode, Wiring.nodeTag, hs]
  · exact routed_code_compatible hb ok hψ c g (.inl (c, q)) (S := fun o => 𝓛.ψ p.change_support_weight_bound o = (g, .inl (c, q)))
      fun o => ⟨fun h => ⟨h, (valid_routing_of_withinBounds ok hψ hb).cell o g (c, q) h⟩, And.left⟩
  · exact routed_code_compatible hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [LayeredLayout.EncodesOptionalNode, LayeredLayout.assembledSourceCode, Wiring.nodeTag, Sum.elim_inr]
    split_ifs with h
    · refine ⟨by simpa using (slot_code_active_iff p hb c g (.inr u)).2 h, ?_⟩
      rintro m ⟨⟩ k
      rfl
    · exact ⟨by simpa using h ∘ (slot_code_active_iff p hb c g (.inr u)).1, fun m h => nomatch h⟩
end Wiring

end
end AuxiliaryTheory.SignedSumProduct
