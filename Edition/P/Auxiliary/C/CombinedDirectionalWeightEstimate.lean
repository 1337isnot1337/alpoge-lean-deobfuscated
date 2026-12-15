/- Reading edition
Combines pairing and flag weight estimates with a decomposition of the true column to
bound the sum of both directional weight allowances.
-/

module

public import P.Auxiliary.F.FixedCoordinateFiberWeightBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {J CodeBit T T' : Type} [Fintype J] [Fintype CodeBit] [Fintype T] [Fintype T']
  {A : FourVertexGadgets x w} (paddedTensor : SlotFactorFamily J CodeBit T x w) (intervalProjection2 : CodeBit ↪ T) (em : CombinedMaskIndex x ↪ Fin w) (e : (Option (degree2 x) ⊕ squareCoords x) ⊕ T ↪ T')

def HasTrueBitWeightBound : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ CodeBit) → F), hasOppositePairs (fun j k => c (j, k)) →
  ∀ z y, paddedTensor κ (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y ≠ 0 →
    ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * pairedFlagCount y b

lemma wt_le_twice_paired_wt {c : J → Bool ⊕ CodeBit → F} {π : J → J} (h : isPairingInvolution c π) {b : J → F}
    (z : ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e : ∀ j, b j = b (π j)) :
    wt b ≤ 2 * wt fun j => b j * c j (.inl false) := by
  have k : ∀ a b : F, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  have k' : ∀ a b : F, a ≠ b → a ≠ 1 → b = 1 := by decide
  have := card_filter_add_card_filter_not (s := univ.filter (b · = 1)) (c · (.inl false) = 1)
  have : #{j | b j = 1 ∧ ¬ c j (.inl false) = 1} ≤ #{j | b j = 1 ∧ c j (.inl false) = 1} := by
    refine card_le_card_of_injOn π (fun j o => ?_) fun i _ j _ o => by rw [← (h i).1, o, (h j).1]
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at o ⊢
    exact ⟨e j ▸ o.1, k' _ _ ((h j).2.2 (not_not.1 fun n => ne_one_iff_eq_zero.2 (z j n) o.1)).1 o.2⟩
  simp only [wt, k, filter_filter] at *
  omega

variable {paddedTensor} {c : J → Bool ⊕ CodeBit → F} {m : J → CombinedMaskIndex x → F} {Y : squareCoords x → MaskPayloadIndex J T x w → F} {f₁ f₂ : Bool × TriBits J x → F}
lemma WeightClassCompression.mask_weight_le_first_flags (h : WeightClassCompression paddedTensor c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j => f₁ (b, j)) := by
  have a : ∑ j, hWitness (fun r => m j (.inl r)) ≤ 2 * ∑ b, wt fun j => f₁ (b, j) := by
    simp only [hWitness, h.one, wt_first_weight_flags, mul_sum]
    rw [sum_wt_comm fun j b => m j (.inl (.inl b))]
    exact sum_le_sum fun b _ => wt_le_twice_paired_wt (chosen_pairing_is_involution c h.hOpp3) (fun j o => congrFun ((h.ok j).1 o) _)
      fun j => congrFun (h.eq j) _
  rw [← sum_wt_comm fun j r => m j (.inl r)]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (by simp) (Nat.mul_le_mul_left _ a)

lemma WeightClassCompression.true_bit_weight_le_second_flags (h5 : HasTrueBitWeightBound paddedTensor) (h : WeightClassCompression paddedTensor c m Y f₁ f₂) :
    ∑ κ, wt (fun r : J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤ 2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, h₀⟩ := h.tr
  simp only [h.two, wt_second_weight_flags, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun κ _ => le_trans (le_of_eq ?_) (sum_le_sum fun b _ =>
    h5 κ.2 _ (slot_mask_pairing_consistency (L := Unit) (chosen_pairing_is_involution c h.hOpp3) h.ok h.eq κ).1 _ _ (h₀ κ) b)
  simp only [weight_eq_sum_single_bit_encodings, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
  omega

lemma wt_tagged_true_column (z : CombinedInputIndex J CodeBit T x w → F) : wt (fun j => taggedConsistencyRows intervalProjection2 em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [weighted_condition_direct_sum, weight_prod_eq_sum_weights, weight_prod_eq_sum_weights, Fintype.sum_option]
  rfl

lemma sum_directional_allowances_le (h1 : PartitionPathRenaming A) (h5 : HasTrueBitWeightBound paddedTensor) {N : ℕ} (hN : card J ≤ N) {z : CombinedInputIndex J CodeBit T x w → F}
    (h : combinedStageValue A paddedTensor z * pairConsistencyIndicator (taggedConsistencyRows intervalProjection2 em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, auxiliary_structure_of_components x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j => taggedConsistencyRows intervalProjection2 em e z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
      ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j))))) + wt fun j => z (.inr (.inr (c, j))) : ℕ) := by
  have L := constraints_of_combined_ne_zero paddedTensor intervalProjection2 em e h1 h
  have hFlagBound := L.mask_weight_le_first_flags
  have hTrueWeightLeSecondFlags := L.true_bit_weight_le_second_flags h5
  have hFirstIndexCardLe := weaken_factorial_parameter fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have hCancelXAddTwo : ((x + 2) * (N * w / (2 * (x + 2))) : ℝ) = N * w / 2 := by field_simp
  rw [wt_tagged_true_column, sum_add_distrib, ← Fintype.sum_prod_type' fun h κ =>
    auxiliary_structure_of_components x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true)))), hCancelXAddTwo, sum_add_distrib (M := ℕ)]
  simp only [auxiliary_structure_of_components, sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_mul, ← Nat.cast_sum, sum_const, card_univ,
    Fintype.card_bool, nsmul_eq_mul, Prod.mk.eta]
  generalize ∑ b, wt (fun j => z (.inl (.inr (.inr (b, j))))) = n₁ at *
  generalize ∑ b, wt (fun j => z (.inr (.inr (b, j)))) = n₂ at *
  rify at hFlagBound hTrueWeightLeSecondFlags hFirstIndexCardLe hN
  push_cast
  have hCastWNonneg : (0 : ℝ) ≤ w := w.cast_nonneg
  nlinarith [mul_le_mul_of_nonneg_right hFlagBound hCastWNonneg, mul_le_mul_of_nonneg_right hFirstIndexCardLe hCastWNonneg, mul_le_mul_of_nonneg_right hN hCastWNonneg,
    mul_le_mul_of_nonneg_left hTrueWeightLeSecondFlags (show (0 : ℝ) ≤ (x + 2) * w by positivity),
    (by positivity : (0 : ℝ) ≤ x * w * n₁), (by positivity : (0 : ℝ) ≤ w * n₁), (by positivity : (0 : ℝ) ≤ N * w)]

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
