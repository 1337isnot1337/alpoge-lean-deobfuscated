/- Reading edition
Shows that routed records encode the intended optional sources and that the resulting
coordinate equations uniquely recover the prescribed data at each stage.
-/

module

public import P.Auxiliary.L.LayeredLayoutAndWirings
public import P.Auxiliary.L.LocalCircuitsWithAdvice

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section

lemma pushforward_eq_of_injective {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) {j : J} {p : P} (h : ν j = p) :
    maskedPushforward (fun _ => 1) ν v p = v j := by
  subst h
  simp only [maskedPushforward, true_and, hν.eq_iff]
  exact sum_indicator_eq_mul_right j v
lemma pushforward_eq_zero_of_no_preimage {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    maskedPushforward (fun _ => 1) ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [bool_indicator_of_false fun e => h ⟨j, e.2⟩, zero_mul]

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
  have act : ∀ i, (indicator2 (𝓛.GroupAction2 c (d i)) : F) = p.layerGateVars c g (.inr (i, .inl true)) := fun i =>
    bool_indicator_congr (by simp [(h i).1])
  have key : (∀ i, y (.inr (i, .inl true)) = p.layerGateVars c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.stageRecordUpdate c (p.wiringCode g) d y k = p.layerGateVars c g k := by
    rintro e (k | ⟨i, (_ | _) | t⟩)
    · rfl
    · simp [LayeredLayout.stageRecordUpdate, e, layerGateVars, indicator_mul, and_comm]
    · exact act i
    · simp only [LayeredLayout.stageRecordUpdate, e, layerGateVars, Sum.elim_inr, Sum.elim_inl]
      rcases hi : p.nodeTag c g i with _ | m
      · simp
      · simp [(h i).2 m hi]
  exact ⟨fun H k => (H k).trans (key (fun i => (H _).trans (act i)) k),
    fun H k => (H k).trans (key (fun i => H _) k).symm⟩

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma encode_stage_bits (c : Fin (𝓛.H + 1)) : binaryEncode (binaryDecode 𝓛.b c) = c := binaryEncode_binaryDecode (c.2.trans_le hb)

lemma slot_code_active_iff (c : Fin (𝓛.H + 1)) (g : BinaryVector 𝓛.T) (u : 𝓛.SourceSlot) :
    𝓛.GroupAction2 c (𝓛.slotSourceCode (p.wiringCode g) g u) ↔ p.layerOf (g, u) = some c := by
  simp only [LayeredLayout.GroupAction2, LayeredLayout.slotSourceCode, wiringCode, Sum.elim_inl, Sum.elim_inr]
  rcases p.layerOf (g, u) with _ | c'
  · simp
  · simp only [Option.elim_some, Option.elim_none, true_and, Option.some.injEq]
    refine ⟨fun e => Fin.ext ?_, fun e => e ▸ rfl⟩
    rw [← encode_stage_bits hb c, ← encode_stage_bits hb c']; exact congrArg binaryEncode e

variable {p} (ok : p.withinBounds)
include ok

omit hb in
lemma raw_record_stage_bit (g : BinaryVector 𝓛.T) (q : 𝓛.Cell2) (t : Fin 𝓛.b) : p.wiringCode g (.inr (.inl q, some t)) = p.change_support_weight_bound (g, q) t := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 g q)
  simp [wiringCode, change_support_weight_bound, e]

lemma encoded_stage_eq_iff (o : BinaryVector 𝓛.T × 𝓛.Cell2) (c : Fin (𝓛.H + 1)) : binaryEncode (p.change_support_weight_bound o) = c ↔ p.layerOf (o.1, .inl o.2) = some c := by
  obtain ⟨c', e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  simp [change_support_weight_bound, e, encode_stage_bits hb, Fin.ext_iff]
lemma stage_fiber_card_le (c : Fin (𝓛.H + 1)) : #{o | binaryEncode (p.change_support_weight_bound o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [encoded_stage_eq_iff hb ok] using ok.2.2.2.2 c
lemma encoded_stage_lt (o : BinaryVector 𝓛.T × 𝓛.Cell2) : binaryEncode (p.change_support_weight_bound o) < 𝓛.H + 1 := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  rw [(encoded_stage_eq_iff hb ok o c).2 e]; exact c.2

variable (hψ : 𝓛.IsGoodHash)
include hψ

lemma routed_code_compatible (c : Fin (𝓛.H + 1)) (g : BinaryVector 𝓛.T) (a : 𝓛.Cell2 ⊕ Fin 𝓛.baseScale2) {S : BinaryVector 𝓛.T × 𝓛.Cell2 → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.change_support_weight_bound o = (g, a) ∧ p.layerOf (o.1, .inl o.2) = some c) :
    𝓛.EncodesOptionalNode c (fun k => p.pushforwardCellCode g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (hψ p.change_support_weight_bound (stage_fiber_card_le hb ok) (encoded_stage_lt hb ok)).1
  have hPsiCoord : ∀ o, 𝓛.ψ p.change_support_weight_bound o = (g, a) → (fun k => p.pushforwardCellCode g (a, k)) = 𝓛.slotSourceCode (p.wiringCode o.1) o.1 (.inl o.2) :=
    fun o e => funext fun k => pushforward_eq_of_injective inj _ e
  split_ifs with h
  · obtain ⟨e, e'⟩ := (hS _).1 h.choose_spec
    rw [hPsiCoord _ e]
    refine ⟨by simpa using (p.slot_code_active_iff hb ..).2 e', ?_⟩
    rintro _ ⟨⟩ k; rfl
  · refine ⟨⟨fun a' => ?_, fun e => absurd rfl e⟩, nofun⟩
    by_cases h' : ∃ o, 𝓛.ψ p.change_support_weight_bound o = (g, a)
    · obtain ⟨o, e⟩ := h'
      rw [hPsiCoord o e] at a'
      exact absurd ⟨o, (hS o).2 ⟨e, (p.slot_code_active_iff hb ..).1 a'⟩⟩ h
    · exact absurd ((pushforward_eq_zero_of_no_preimage _ h').symm.trans a'.1) zero_ne_one

lemma assembled_code_compatible (c : Fin (𝓛.H + 1)) (g : BinaryVector 𝓛.T) (i : 𝓛.PortIndex) :
    𝓛.EncodesOptionalNode c (𝓛.assembledSourceCode c (p.wiringCode g) g (p.pushforwardCellCode g) i) (p.nodeTag c g i) := by
  rcases i with s | q | r | u
  · simp only [LayeredLayout.EncodesOptionalNode, LayeredLayout.GroupAction2, LayeredLayout.assembledSourceCode, LayeredLayout.localSourceCode, wiringCode, nodeTag, Sum.elim_inl, Sum.elim_inr]
    rcases p.src (g, c, s.1) s.2 with _ | n <;> simp
  · simp only [LayeredLayout.assembledSourceCode, nodeTag, Sum.elim_inr, Sum.elim_inl]
    exact routed_code_compatible hb ok hψ c g (.inl (c, q)) fun o => ⟨fun e => ⟨e, (encoded_stage_eq_iff hb ok o c).1
      ((hψ p.change_support_weight_bound (stage_fiber_card_le hb ok) (encoded_stage_lt hb ok)).2 o g _ e)⟩, And.left⟩
  · simp only [LayeredLayout.assembledSourceCode, nodeTag, Sum.elim_inr, Sum.elim_inl]
    exact routed_code_compatible hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [LayeredLayout.EncodesOptionalNode, LayeredLayout.assembledSourceCode, nodeTag, Sum.elim_inr, p.slot_code_active_iff hb]
    split_ifs with e
    · refine ⟨by simp [e], ?_⟩
      rintro _ ⟨⟩ k; rfl
    · simp [e]
end Wiring

end
end AuxiliaryTheory.SignedSumProduct
