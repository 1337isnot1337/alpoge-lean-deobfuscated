/- Reading edition
Defines cell labels, slices, auxiliary values and joined gate inputs for a wiring over a
layered layout, and shows routed port values recover node values and the consistency
indicator expresses source agreement.
-/

module
public import P.Auxiliary.W.WiringBoundaryPortPairing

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

def LayeredLayout.evaluate (𝓛 : LayeredLayout) (w : BinaryVector 𝓛.T × (𝓛.Cell2 ⊕ Fin 𝓛.layoutScale) → LatticeExpression (𝓛.l + 1))
    (y : BinaryVector 𝓛.T × Fin 𝓛.firstRadius → LatticeExpression (𝓛.l + 1)) (n : 𝓛.IsPlaneNorm) : LatticeExpression (𝓛.l + 1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))

namespace Wiring
variable {𝓛 : LayeredLayout} (p : Wiring 𝓛) (w : BinaryVector 𝓛.T × (𝓛.Cell2 ⊕ Fin 𝓛.layoutScale) → LatticeExpression (𝓛.l + 1))
  (y : BinaryVector 𝓛.T × Fin 𝓛.firstRadius → LatticeExpression (𝓛.l + 1))

def cellLabel (j : BinaryVector (𝓛.l + 1)) : BinaryVector 𝓛.T × (𝓛.Cell2 ⊕ Fin 𝓛.baseScale2) → F :=
  maskedPushforward (fun _ => 1) (𝓛.ψ p.change_support_weight_bound) fun o => w (o.1, .inl o.2) j
def slice2 (s : F) : 𝓛.CellAssignment := fun g k => p.cellLabel w (Fin.cons s k.2) (g, .inl k.1)
def auxAssignment (g : BinaryVector 𝓛.T) (k : 𝓛.AuxIndex × BinaryVector (𝓛.l + 1)) : F :=
  k.1.elim (fun r => p.cellLabel w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
def joinShiftedUnit (j : 𝓛.GateIndex) : 𝓛.GateInput → F := Sum.elim (p.gateCoeffs j) fun s => (p.src j s.1).elim 0 (𝓛.evaluate w y) s.2

variable {p w y} {c : Fin (𝓛.H + 1)} {γ : 𝓛.ControlAssignment}

lemma cellLabel_psi (hψ : p.IsInjectiveLayerRouting) (j : BinaryVector (𝓛.l + 1)) (o : BinaryVector 𝓛.T × 𝓛.Cell2) :
    p.cellLabel w j (𝓛.ψ p.change_support_weight_bound o) = w (o.1, .inl o.2) j :=
  masked_pushforward_at_image hψ.inj _ o

lemma lookup_eq_cell (hψ : p.IsInjectiveLayerRouting) (hγ : ∀ g k, γ g (.inr k) = p.auxAssignment w y g k)
    (sl : (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F) {g : BinaryVector 𝓛.T} {i : 𝓛.PortIndex} {n : 𝓛.IsPlaneNorm}
    (hi : p.nodeTag c g i = some n) (li : ¬ i.isLeft) :
    𝓛.portValue (p.layerInput c (γ, (𝓛.splitCellAssignment c (p.slice2 w 0)).1, (𝓛.splitCellAssignment c (p.slice2 w 1)).1) g) sl i = 𝓛.evaluate w y n := by
  rcases i with s | q | r | u
  · exact absurd rfl li
  · obtain ⟨o, ho, rfl⟩ := (cell_slot_occurrence_iff hψ).1 hi
    funext j
    have e : ∀ s, p.cellLabel w (Fin.cons s (Fin.tail j)) (g, .inl (c, q)) =
        w (o.1, .inl o.2) (Fin.cons s (Fin.tail j)) := fun s => by rw [← ho, cellLabel_psi hψ]
    conv_rhs => rw [← Fin.cons_self_tail j]
    rcases @zmod2_eq_zero_or_one Val.empty2 (j 0) with h | h <;> simp [LayeredLayout.portValue, Wiring.layerInput, LayeredLayout.splitCellAssignment, slice2, LayeredLayout.evaluate, h, e]
  · obtain ⟨o, ho, -, rfl⟩ := (overflow_slot_occurrence_iff hψ).1 hi
    funext j
    simp [LayeredLayout.portValue, Wiring.layerInput, hγ, auxAssignment, LayeredLayout.evaluate, ← ho, cellLabel_psi hψ]
  · obtain ⟨-, rfl⟩ := local_slot_occurrence_iff.1 hi
    funext j
    rcases u with u | a <;> simp [LayeredLayout.portValue, Wiring.layerInput, hγ, auxAssignment, LayeredLayout.evaluate]

lemma consistency_indicator_eq (hp : p.withinBounds) (hψ : p.IsInjectiveLayerRouting) (hγ : ∀ g k, γ g (.inr k) = p.auxAssignment w y g k)
    (sl : BinaryVector 𝓛.T → (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F) {x : BinaryVector 𝓛.T → 𝓛.LayerInputIndex → F}
    (hx : x = p.layerInput c (γ, (𝓛.splitCellAssignment c (p.slice2 w 0)).1, (𝓛.splitCellAssignment c (p.slice2 w 1)).1)) :
    globalFlaggedConsistency (fun g (k : 𝓛.PortIndex × ((Bool ⊕ 𝓛.CodeBit) ⊕ BinaryVector (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.portValue (x g) (sl g) k.1)) =
    indicator2 (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.evaluate w y n) := by
  subst hx
  rw [globalFlaggedConsistency, @pairing_indicator_eq Val.empty2]
  apply bool_indicator_congr
  refine (pairing_iff_selected_values (fun i : BinaryVector 𝓛.T × 𝓛.PortIndex => p.nodeTag c i.1 i.2) (fun i => i.2.isLeft) 𝓛.centeredMatrixOfCode
    𝓛.nameCode_injective (𝓛.evaluate w y) ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · intro i; by_cases h : p.nodeTag c i.1 i.2 = none <;> simp [Wiring.layerInput, Wiring.layerGateVars, h]
  · intro i n hn; simp [Wiring.layerInput, Wiring.layerGateVars, hn]
  · intro i n hn; funext k; simp [Wiring.layerInput, Wiring.layerGateVars, hn]
  · exact fun i k n hi hk e => occurrence_unique_on_side hp hψ i k hi hk e
  · exact fun i n hi => exists_opposite_occurrence hp hψ i hi
  · exact fun i n hi li => lookup_eq_cell hψ hγ (sl i.1) hi li
  · constructor
    · intro h g s n hs; exact h (g, .inl s) n hs rfl
    · rintro h ⟨g, s | s⟩ n hn hl
      · exact h g s n hn
      · simp at hl

lemma aux_space_eval (hp : p.withinBounds) (hψ : p.IsInjectiveLayerRouting) (hγ : ∀ g k, γ g (.inr k) = p.auxAssignment w y g k)
    (Φ : (BinaryVector 𝓛.T → 𝓛.BlockIndex × 𝓛.GateInput → F) → LaurentPoly) :
    𝓛.leadingCoefficientSpace Φ (p.layerInput c (γ, (𝓛.splitCellAssignment c (p.slice2 w 0)).1, (𝓛.splitCellAssignment c (p.slice2 w 1)).1)) =
      Φ fun g k => p.joinShiftedUnit w y (g, c, k.1) k.2 := by
  set encodeMap : BinaryVector 𝓛.T → (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F :=
    fun g s => (p.src (g, c, s.1.1) s.1.2).elim 0 (𝓛.evaluate w y) s.2 with hCoordEq8
  unfold LayeredLayout.leadingCoefficientSpace
  calc _ = ∑ sl : BinaryVector 𝓛.T → (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F, indicator2 (sl = encodeMap) *
        Φ (fun g q => q.2.elim (fun k => p.gateCoeffs (g, c, q.1) k) fun s => sl g ((q.1, s.1), s.2)) := by
        refine Finset.sum_congr rfl fun sl _ => ?_
        rw [consistency_indicator_eq hp hψ hγ sl rfl, ← mul_assoc, indicator_mul]
        congr 1
        apply bool_indicator_congr
        constructor
        · rintro ⟨h0, h1⟩
          funext g ⟨s, j⟩
          cases hs : p.src (g, c, s.1) s.2 with
          | none => simpa [hCoordEq8, hs] using h0 g s j (by simp [Wiring.layerInput, Wiring.layerGateVars, occurrence_source, hs])
          | some n => simpa [hCoordEq8, hs] using congrFun (h1 g s n hs) j
        · rintro rfl
          refine ⟨fun g s j h => ?_, fun g s n hs => ?_⟩
          · cases hs : p.src (g, c, s.1) s.2 with
            | none => simp [hCoordEq8, hs]
            | some n => simp [Wiring.layerInput, Wiring.layerGateVars, occurrence_source, hs] at h
          · funext j; simp [hCoordEq8, hs]
    _ = _ := by rw [sum_indicator_eq_mul_right]; rfl
end Wiring

end
end AuxiliaryTheory.SignedSumProduct
