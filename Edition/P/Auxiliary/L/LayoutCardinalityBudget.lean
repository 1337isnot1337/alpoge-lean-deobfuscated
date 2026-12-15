/- Reading edition
Derives cardinality bounds for individual layout components and combines them into a total
size bound of s + Nq¹⁰⁰.
-/

module

public import P.Auxiliary.W.WiringFromInjectiveTags

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section

namespace WiringConstruction
variable {𝓛 : LayeredLayout} {N q s : ℕ}

def LayoutSizeBound (𝓛 : LayeredLayout) (N : ℕ) : Prop :=
  card 𝓛.GateIndex * (card 𝓛.BoxOutputIndex + card 𝓛.BoxRow) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.firstRadius + 𝓛.auxWidth + 1) ≤ N

namespace LayoutSizeBound
variable (h : LayoutSizeBound 𝓛 N)
include h
lemma card_gate_row_add_card_le : card (𝓛.GateIndex × 𝓛.BoxRow) + card (RadiusVectorIndex 𝓛) ≤ N := by
  have e : card (RadiusVectorIndex 𝓛) = 2 ^ 𝓛.T * 𝓛.firstRadius := by simp
  rw [Fintype.card_prod, e]
  simp only [LayoutSizeBound, mul_add] at h
  omega
lemma card_planeNorm_succ_le_two_mul : card 𝓛.IsPlaneNorm + 1 ≤ 2 * N := by
  have e : card 𝓛.IsPlaneNorm = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + 2 * (2 ^ 𝓛.T * 𝓛.firstRadius) + 2 ^ 𝓛.T * 𝓛.auxWidth := by simp; ring
  have := Nat.two_pow_pos 𝓛.T
  simp only [LayoutSizeBound, mul_add, mul_one] at h
  omega
lemma row_parameter_card_le : card 𝓛.GateIndex * card 𝓛.BoxOutputIndex ≤ N := by simp only [LayoutSizeBound, mul_add] at h; omega
lemma replicate2 : 2 ^ 𝓛.T ≤ N := by simp only [LayoutSizeBound, mul_add] at h; omega

variable {AuxiliaryBounds : Type} [Fintype AuxiliaryBounds]
lemma expanded_row_card_le (h3 : card AuxiliaryBounds + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.GateIndex * card (𝓛.BoxOutputIndex ⊕ 𝓛.BoxRow × ((Bool ⊕ 𝓛.CodeBit) ⊕ Option AuxiliaryBounds ⊕ Unit)) ≤ N * q := by
  have a : card ((Bool ⊕ 𝓛.CodeBit) ⊕ Option AuxiliaryBounds ⊕ Unit) ≤ q := by simp; omega
  have b : card 𝓛.GateIndex * (card 𝓛.BoxOutputIndex + card 𝓛.BoxRow) ≤ N := le_of_add_le_left h
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.BoxRow]
  calc _ ≤ card 𝓛.GateIndex * (card 𝓛.BoxOutputIndex * q + card 𝓛.BoxRow * q) := by
        gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
    _ = card 𝓛.GateIndex * (card 𝓛.BoxOutputIndex + card 𝓛.BoxRow) * q := by ring
    _ ≤ _ := by gcongr
lemma row_optional_tag_card_le (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.GateIndex × 𝓛.BoxRow) × Option 𝓛.CodeBit) ≤ N * q := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (le_of_add_le_left h.card_gate_row_add_card_le) (by simp; omega)
lemma gradedFamily (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.IsPlaneNorm × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul (le_of_add_le_left h.card_planeNorm_succ_le_two_mul) (by simpa)
lemma slot_optional_label_card_le (h3 : card AuxiliaryBounds + 1 ≤ q) : card (Fin (card (RadiusVectorIndex 𝓛)) × Option AuxiliaryBounds) ≤ N * q := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (le_of_add_le_right h.card_gate_row_add_card_le) (by simpa)
lemma addressed_optional_row_card_le (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (BinaryVector 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.BlockIndex) × (𝓛.BoxOutputIndex ⊕ 𝓛.BoxRow × Option 𝓛.CodeBit) ⊕
      (𝓛.Cell2 ⊕ Fin 𝓛.firstRadius × Bool ⊕ Fin 𝓛.auxWidth) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (BinaryVector 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.BlockIndex) × (𝓛.BoxOutputIndex ⊕ 𝓛.BoxRow × Option 𝓛.CodeBit) ⊕
      (𝓛.Cell2 ⊕ Fin 𝓛.firstRadius × Bool ⊕ Fin 𝓛.auxWidth) × Option (Fin 𝓛.b))) = card 𝓛.GateIndex * card 𝓛.BoxOutputIndex +
      card ((𝓛.GateIndex × 𝓛.BoxRow) × Option 𝓛.CodeBit) + card (𝓛.IsPlaneNorm × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by simp; ring
  have := h.row_parameter_card_le
  have := h.replicate2
  have := h.row_optional_tag_card_le (q := q) (by omega)
  have := h.gradedFamily (q := q) (by omega)
  have := Nat.le_mul_of_pos_right N (show 0 < q by omega)
  omega
lemma total_layout_size_le (h3 : card AuxiliaryBounds + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.GateIndex × (𝓛.BoxOutputIndex ⊕ 𝓛.BoxRow × ((Bool ⊕ 𝓛.CodeBit) ⊕ Option AuxiliaryBounds ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (RadiusVectorIndex 𝓛)) × Option AuxiliaryBounds) ⊕
      (𝓛.GateIndex × 𝓛.BoxRow) × Option 𝓛.CodeBit) ⊕ 𝓛.IsPlaneNorm × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (BinaryVector 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.BlockIndex) × (𝓛.BoxOutputIndex ⊕ 𝓛.BoxRow × Option 𝓛.CodeBit) ⊕
        (𝓛.Cell2 ⊕ Fin 𝓛.firstRadius × Bool ⊕ Fin 𝓛.auxWidth) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have := h.expanded_row_card_le (AuxiliaryBounds := AuxiliaryBounds) (q := q) (by omega)
  have := h.row_optional_tag_card_le (q := q) (by omega)
  have := h.gradedFamily (q := q) (by omega)
  have := h.slot_optional_label_card_le (AuxiliaryBounds := AuxiliaryBounds) (q := q) (by omega)
  have := h.addressed_optional_row_card_le (q := q) (by omega)
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h.replicate2
  have : 17 ≤ N * q := by nlinarith
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have : 11 * (N * q) + 9 * (N * q ^ 4) ≤ N * q ^ 100 := by
    have : N * q ≤ N * q ^ 1 := by simp
    nb
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_empty,
    Fintype.card_prod 𝓛.GateIndex, mul_assoc 3]
  omega
end LayoutSizeBound

end WiringConstruction
end
end AuxiliaryTheory.SignedSumProduct
