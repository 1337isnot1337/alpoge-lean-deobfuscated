/- Reading edition
Derives from a single matrix-and-degree budget N a collection of cardinality bounds on
gate, slot, node and record index types of a layered layout, each linear in N times a
parameter q.
-/

module
public import P.Auxiliary.W.WiringFromTagAssignments

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section

namespace LayoutEncoding
variable {𝓛 : LayeredLayout} {N q s : ℕ}

def LayoutSizeBound (𝓛 : LayeredLayout) (N : ℕ) : Prop :=
  card 𝓛.GateIndex * (card 𝓛.WireIndex + card 𝓛.BoxRow) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.firstRadius + 𝓛.layoutScale + 1) ≤ N

private lemma card_binary_vector (n : ℕ) : card (BinaryVector n) = 2 ^ n := by
  simp [BinaryVector]

namespace LayoutSizeBound
variable (h : LayoutSizeBound 𝓛 N)
include h
lemma card_gate_row_add_card_le : card (𝓛.GateIndex × 𝓛.BoxRow) + card (RadiusVectorIndex 𝓛) ≤ N := by
  simp only [LayoutSizeBound, RadiusVectorIndex, LayeredLayout.GateIndex, Fintype.card_prod, Fintype.card_fin, card_binary_vector, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma card_planeNorm_succ_le_two_mul : card 𝓛.IsPlaneNorm + 1 ≤ 2 * N := by
  simp only [LayoutSizeBound, LayeredLayout.GateIndex, LayeredLayout.IsPlaneNorm, LayeredLayout.Cell2, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, card_binary_vector] at h ⊢
  ring_nf at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma row_parameter_card_le : card 𝓛.GateIndex * card 𝓛.WireIndex ≤ N := by
  simp only [LayoutSizeBound, LayeredLayout.GateIndex, Fintype.card_prod, Fintype.card_fin, card_binary_vector, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma replicate2 : 2 ^ 𝓛.T ≤ N := by
  simp only [LayoutSizeBound, LayeredLayout.GateIndex, Fintype.card_prod, Fintype.card_fin, card_binary_vector, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega

variable {AuxiliaryBounds : Type} [Fintype AuxiliaryBounds]
lemma expanded_row_card_le (h3 : card AuxiliaryBounds + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.GateIndex * card (𝓛.WireIndex ⊕ 𝓛.BoxRow × ((Bool ⊕ 𝓛.CodeBit) ⊕ Option AuxiliaryBounds ⊕ Unit)) ≤ N * q := by
  have hx : card (𝓛.WireIndex ⊕ 𝓛.BoxRow × ((Bool ⊕ 𝓛.CodeBit) ⊕ Option AuxiliaryBounds ⊕ Unit)) ≤ (card 𝓛.WireIndex + card 𝓛.BoxRow) * q := by
    simp only [LayeredLayout.CodeBit, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_option, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul_left (card 𝓛.BoxRow) h3]
  have : card 𝓛.GateIndex * (card 𝓛.WireIndex + card 𝓛.BoxRow) ≤ N := le_trans (Nat.le_add_right _ _) h
  calc _ ≤ card 𝓛.GateIndex * ((card 𝓛.WireIndex + card 𝓛.BoxRow) * q) := Nat.mul_le_mul_left _ hx
    _ ≤ N * q := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ this
lemma row_optional_tag_card_le (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.GateIndex × 𝓛.BoxRow) × Option 𝓛.CodeBit) ≤ N * q := by
  rw [Fintype.card_prod (𝓛.GateIndex × 𝓛.BoxRow) (Option 𝓛.CodeBit), Fintype.card_option]
  have := card_gate_row_add_card_le h
  calc card (𝓛.GateIndex × 𝓛.BoxRow) * (card 𝓛.CodeBit + 1) ≤ card (𝓛.GateIndex × 𝓛.BoxRow) * q :=
        Nat.mul_le_mul_left _ (by simp only [LayeredLayout.CodeBit, Fintype.card_sum, Fintype.card_fin]; omega)
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma gradedFamily (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.IsPlaneNorm × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod 𝓛.IsPlaneNorm (Option (Fin 𝓛.b)), Fintype.card_option, Fintype.card_fin]
  have := card_planeNorm_succ_le_two_mul h
  calc card 𝓛.IsPlaneNorm * (𝓛.b + 1) ≤ card 𝓛.IsPlaneNorm * q := Nat.mul_le_mul_left _ h3
    _ ≤ (2 * N) * q := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (N * q) := by ring
lemma slot_optional_label_card_le (h3 : card AuxiliaryBounds + 1 ≤ q) : card (Fin (card (RadiusVectorIndex 𝓛)) × Option AuxiliaryBounds) ≤ N * q := by
  rw [Fintype.card_prod (Fin (card (RadiusVectorIndex 𝓛))) (Option AuxiliaryBounds), Fintype.card_option, Fintype.card_fin]
  have := card_gate_row_add_card_le h
  calc card (RadiusVectorIndex 𝓛) * (card AuxiliaryBounds + 1) ≤ card (RadiusVectorIndex 𝓛) * q := Nat.mul_le_mul_left _ h3
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma addressed_optional_row_card_le (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (BinaryVector 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.BlockIndex) × (𝓛.WireIndex ⊕ 𝓛.BoxRow × Option 𝓛.CodeBit) ⊕
      (𝓛.Cell2 ⊕ Fin 𝓛.firstRadius × Bool ⊕ Fin 𝓛.layoutScale) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (BinaryVector 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.BlockIndex) × (𝓛.WireIndex ⊕ 𝓛.BoxRow × Option 𝓛.CodeBit) ⊕
      (𝓛.Cell2 ⊕ Fin 𝓛.firstRadius × Bool ⊕ Fin 𝓛.layoutScale) × Option (Fin 𝓛.b))) = card 𝓛.GateIndex * card 𝓛.WireIndex + card ((𝓛.GateIndex × 𝓛.BoxRow) × Option 𝓛.CodeBit) +
      card (𝓛.IsPlaneNorm × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by
    simp only [LayeredLayout.GateIndex, LayeredLayout.IsPlaneNorm, LayeredLayout.Cell2, LayeredLayout.CodeBit, Fintype.card_prod, Fintype.card_sum, Fintype.card_option,
      Fintype.card_fin, Fintype.card_bool, card_binary_vector]
    ring
  have := row_parameter_card_le h
  have := row_optional_tag_card_le h (q := q) (by omega)
  have := gradedFamily h (q := q) (by omega)
  have := replicate2 h
  have : N ≤ N * q := Nat.le_mul_of_pos_right _ (by omega)
  omega
lemma total_layout_size_le (h3 : card AuxiliaryBounds + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.GateIndex × (𝓛.WireIndex ⊕ 𝓛.BoxRow × ((Bool ⊕ 𝓛.CodeBit) ⊕ Option AuxiliaryBounds ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (RadiusVectorIndex 𝓛)) × Option AuxiliaryBounds) ⊕
      (𝓛.GateIndex × 𝓛.BoxRow) × Option 𝓛.CodeBit) ⊕ 𝓛.IsPlaneNorm × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (BinaryVector 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.BlockIndex) × (𝓛.WireIndex ⊕ 𝓛.BoxRow × Option 𝓛.CodeBit) ⊕
        (𝓛.Cell2 ⊕ Fin 𝓛.firstRadius × Bool ⊕ Fin 𝓛.layoutScale) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have e : card ((((𝓛.GateIndex × (𝓛.WireIndex ⊕ 𝓛.BoxRow × ((Bool ⊕ 𝓛.CodeBit) ⊕ Option AuxiliaryBounds ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (RadiusVectorIndex 𝓛)) × Option AuxiliaryBounds) ⊕
      (𝓛.GateIndex × 𝓛.BoxRow) × Option 𝓛.CodeBit) ⊕ 𝓛.IsPlaneNorm × Option (Fin 𝓛.b)) = card 𝓛.GateIndex * card (𝓛.WireIndex ⊕ 𝓛.BoxRow × ((Bool ⊕ 𝓛.CodeBit) ⊕ Option AuxiliaryBounds ⊕ Unit)) + 1 +
      card (Fin (card (RadiusVectorIndex 𝓛)) × Option AuxiliaryBounds) + card ((𝓛.GateIndex × 𝓛.BoxRow) × Option 𝓛.CodeBit) +
      card (𝓛.IsPlaneNorm × Option (Fin 𝓛.b)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
  have hMulAssoc : 3 * N * q ^ 4 = 3 * (N * q ^ 4) := by ring
  rw [e, hMulAssoc, Fintype.card_empty, pow_zero]
  have := expanded_row_card_le h (q := q) (AuxiliaryBounds := AuxiliaryBounds) (by omega)
  have := slot_optional_label_card_le h (q := q) (AuxiliaryBounds := AuxiliaryBounds) (by omega)
  have := row_optional_tag_card_le h (q := q) (by omega)
  have := gradedFamily h (q := q) (by omega)
  have := addressed_optional_row_card_le h (q := q) (by omega)
  have hq : 2 ≤ q := by omega
  have hNqLe : N * q ≤ N * q ^ 4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) q)
  have hTwentyLe : 20 * (N * q ^ 4) ≤ N * q ^ 100 :=
    calc 20 * (N * q ^ 4) = N * (20 * q ^ 4) := by ring
      _ ≤ N * (q ^ 96 * q ^ 4) := by gcongr; exact le_trans (by norm_num) (Nat.pow_le_pow_left hq 96)
      _ = N * q ^ 100 := by ring
  have hHundredLeNq : 100 ≤ N * q :=
    le_trans (by omega) (Nat.le_mul_of_pos_left q (le_trans Nat.one_le_two_pow (replicate2 h)))
  omega
end LayoutSizeBound

end LayoutEncoding
end
end AuxiliaryTheory.SignedSumProduct
