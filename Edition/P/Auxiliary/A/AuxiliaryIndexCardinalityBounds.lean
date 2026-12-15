/- Reading edition
Computes and bounds the sizes of slot, mask, tagged slot, weight-flag, translated-row,
consistency-row and auxiliary index types polynomially in x+2, the row count N and width
w, then combines them into overall parameter bounds.
-/

module
public import P.Auxiliary.C.CombinedStageConsistencyRows

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w N τ C₁ s : ℕ} {J CodeBit : Type} [Fintype J] [Fintype CodeBit]

lemma card_direction_slot : card (squareCoords x) = 2 * (x + 2) := by
  simp [squareCoords]
lemma card_mask_index : card (CombinedMaskIndex x) = 3 * x + 7 := by
  simp [CombinedMaskIndex, MaskIndex, squareCoords]; ring
lemma card_row_aux_index_le (h : 3 * x + 7 ≤ w) : card (periodMatrix3 x w) ≤ 2 * (x + 2) * w := by
  simp [periodMatrix3, CombinedMaskIndex, MaskIndex, squareCoords]
  nlinarith
lemma card_tagged_slot_index_le : card (TaggedSlotIndex x w) ≤ 2 * (x + 2) ^ 2 * w := by
  simp only [TaggedSlotIndex, BlockCoordinate, Fintype.card_prod, Fintype.card_sigma, Fintype.card_bool, Fintype.card_fin]
  have hs : ∑ c : Fin (x + 2), (c : ℕ) * w ≤ ∑ _c : Fin (x + 2), (x + 2) * w := by
    gcongr with c
    exact c.2.le
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  nlinarith
lemma card_weight_flag_index_le (hN : card J ≤ N) : card (TriBits J x) ≤ 5 * (x + 2) * N := by
  simp [TriBits, squareCoords]
  nlinarith [Nat.mul_le_mul_left (x + 2) hN]
lemma card_translated_row_index_le (hN : card J ≤ N) : card (squareCoords x × J × TransferRowIndex (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  simp [squareCoords, TransferRowIndex]
  nlinarith [Nat.mul_le_mul hN (show 4 * (x + 1) + 6 + 4 ≤ 10 * (x + 2) by omega), Nat.zero_le x]
lemma card_consistency_row_index_le (hN : card J ≤ N) : card (ConsistencyRowIndex J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have e : card (ConsistencyRowIndex J x) = (x + 4) * card J + card (squareCoords x × J × TransferRowIndex (x + 1)) := by
    simp only [ConsistencyRowIndex, MaskIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin]
    ring
  rw [e]
  have hj := card_translated_row_index_le (x := x) hN
  have h1 : (x + 4) * card J ≤ 80 * (x + 2) ^ 2 * N :=
    Nat.mul_le_mul (show x + 4 ≤ 80 * (x + 2) ^ 2 by nlinarith) hN
  linarith
lemma add_two_le_square : x + 2 ≤ (x + 2) ^ 2 := by
  nlinarith

lemma card_aux_indices_add_le (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (FirstAuxIndex J x w) + card (SecondAuxIndex J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have hw : 1 ≤ w := by omega
  have e1 : card (FirstAuxIndex J x w) = card J * (card (periodMatrix3 x w) + card (TaggedSlotIndex x w)) + 2 * card (TriBits J x) := by
    simp only [FirstAuxIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  have e2 : card (SecondAuxIndex J (Fin (τ + C₁)) x w) =
      card (squareCoords x) * (card J * (4 * x + 14) * (τ + C₁ + w + 2)) + 2 * card (TriBits J x) := by
    simp only [SecondAuxIndex, MaskPayloadIndex, TransferRowIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  rw [e1, e2, card_direction_slot]
  have hWeightFlagCardLe := card_weight_flag_index_le (x := x) hN
  have hCardJMulCardSumBound : card J * (card (periodMatrix3 x w) + card (TaggedSlotIndex x w)) ≤ N * (2 * (x + 2) * w + 2 * (x + 2) ^ 2 * w) :=
    Nat.mul_le_mul hN (Nat.add_le_add (card_row_aux_index_le h) card_tagged_slot_index_le)
  have hScaledCardJProductBound : 2 * (x + 2) * (card J * (4 * x + 14) * (τ + C₁ + w + 2)) ≤
      2 * (x + 2) * (N * (10 * (x + 2)) * (2 * w)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hN (by omega)) (by omega))
  have hLinearNWLeSquareNW : (x + 2) * N * w ≤ (x + 2) ^ 2 * N * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_right N add_two_le_square)
  have hLinearNLeSquareNW : (x + 2) * N * 1 ≤ (x + 2) ^ 2 * N * w := Nat.mul_le_mul (Nat.mul_le_mul_right N add_two_le_square) hw
  linarith

lemma card_selected_index_le (hN : card J ≤ N) (hT : card CodeBit ≤ τ) : card (IsPlaneNorm J CodeBit x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have e : card (IsPlaneNorm J CodeBit x) = card J * (2 + card CodeBit) + card J * card (CombinedMaskIndex x) +
      card (squareCoords x × J × TransferRowIndex (x + 1)) + 2 * card (TriBits J x) + 2 * card (TriBits J x) := by
    simp only [IsPlaneNorm, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    ring
  rw [e, card_mask_index]
  have hj := card_translated_row_index_le (x := x) hN
  have hWeightFlagCardLe := card_weight_flag_index_le (x := x) hN
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have m1 : card J * (2 + card CodeBit) ≤ N * (τ + 2) := Nat.mul_le_mul hN (by omega)
  have hCardJLinearBound : card J * (3 * x + 7) ≤ N * (4 * (x + 2) ^ 2) :=
    Nat.mul_le_mul hN (by nlinarith)
  have hNTauLeSquareNTau : N * τ ≤ (x + 2) ^ 2 * N * τ := Nat.mul_le_mul_right τ hP
  have hLinearNLeSquareN : (x + 2) * N ≤ (x + 2) ^ 2 * N := Nat.mul_le_mul_right N add_two_le_square
  nlinarith

lemma quadratic_base_le_power (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × TriBits J x) + (card (Bool × TriBits J x) +
    (card J * (200 * (s + x * w + card (periodMatrix3 x w) + card (TaggedSlotIndex x w))) + card (squareCoords x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have hw : 1 ≤ s + w := by omega
  have hB : card (Bool × TriBits J x) ≤ 10 * (x + 2) * N := by
    rw [Fintype.card_prod, Fintype.card_bool]
    linarith [card_weight_flag_index_le (x := x) hN]
  have hi : 200 * (s + x * w + card (periodMatrix3 x w) + card (TaggedSlotIndex x w)) ≤
      200 * (s + x * w + 2 * (x + 2) * w + 2 * (x + 2) ^ 2 * w) := by
    linarith [card_row_aux_index_le h, card_tagged_slot_index_le (x := x) (w := w)]
  have hCardMulLe7 := Nat.mul_le_mul hN hi
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have hx : x ≤ (x + 2) ^ 2 := by nlinarith
  have hLinearNLeSquareNSum : (x + 2) * N * 1 ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul (Nat.mul_le_mul_right N add_two_le_square) hw
  have hSum8 : N * s ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul hP (Nat.le_add_right s w)
  have hXNWLeSquareNSum : x * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N hx) (Nat.le_add_left w s)
  have hLinearNWLeSquareNSum : (x + 2) * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N add_two_le_square) (Nat.le_add_left w s)
  have hSquareNWLeSquareNSum : (x + 2) ^ 2 * N * w ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul_left _ (Nat.le_add_left w s)
  have hLinearLeQuadratic : (x + 2) * C₁ * N * (s + w) ≤ (x + 2) ^ 2 * C₁ * N * (s + w) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (Nat.mul_le_mul_right C₁ add_two_le_square))
  have hOneLeZ2 := Nat.zero_le ((x + 2) ^ 2 * N * (s + w))
  have hProductNonneg12 := Nat.zero_le ((x + 2) ^ 2 * C₁ * N * (s + w))
  rw [card_direction_slot]
  linarith

lemma combined_box_parameters_le (hN : card J ≤ N) : card J * (2 * s) + card (squareCoords x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (squareCoords x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have hCardMulLe7 : card J * (2 * s) ≤ N * (2 * s) := Nat.mul_le_mul_right _ hN
  have hSum8 : N * s ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul hP (Nat.le_add_right s w)
  have hLinearLeQuadratic : (x + 2) * C₁ * N * (s + w) ≤ (x + 2) ^ 2 * C₁ * N * (s + w) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (Nat.mul_le_mul_right C₁ add_two_le_square))
  have hConsecNWLeSquareNSum : (x + 2) * (x + 1) * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N (by nlinarith)) (Nat.le_add_left w s)
  have hOneLeZ2 := Nat.zero_le ((x + 2) ^ 2 * N * (s + w))
  have hProductNonneg12 := Nat.zero_le ((x + 2) ^ 2 * C₁ * N * (s + w))
  rw [card_direction_slot]
  constructor <;> linarith

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
