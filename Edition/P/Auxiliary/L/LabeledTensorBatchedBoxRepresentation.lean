/- Reading edition
Defines constrained products of local factors and labeled tensors, shows their product
with a support selector factors through a consistency indicator, and bounds norms and
variable ranges to obtain batched box representations.
-/

module

public import P.Auxiliary.P.PairedRowSplitGadgetRepresentations
import P.Auxiliary.B.BoxTensorLayoutAndSizeBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s u m : ℕ} {p : GadgetParams} {J CodeBit T : Type} [Fintype J] [Fintype CodeBit] [Fintype T]
  (A : FourVertexGadgets x w) (paddedTensor : SlotFactorFamily J CodeBit T x w) (intervalProjection2 : CodeBit ↪ T) (em : CombinedMaskIndex x ↪ Fin w) (c : J → Bool ⊕ CodeBit → F)
  (y : J → BlockCoordinate x w → F) (t : J → Bool × BlockCoordinate x w → F)

def localFactorProduct (u : J → periodMatrix3 x w → F) (σ : J → TaggedSlotIndex x w → F) : LaurentPoly := ∏ j, squareInterp A (c j) (u j) (σ j) (y j) (t j)
def taggedFactorProduct (u : J → periodMatrix3 x w → F) (σ : J → TaggedSlotIndex x w → F) (Y : squareCoords x → MaskPayloadIndex J T x w → F) : LaurentPoly :=
  localFactorProduct A c y t u σ * ∏ κ, translateWitt paddedTensor c (fun j k => u j (.inl k)) σ κ (Y κ)
def SupportedOnSelector (u : J → periodMatrix3 x w → F) (Y : squareCoords x → MaskPayloadIndex J T x w → F) : LaurentPoly :=
  (∏ o, pairConsistencyIndicator (pairConsistencyInput intervalProjection2 em c u o)) * ∏ κ, pairConsistencyIndicator (Y κ)
def HasLocalBoxRepresentations (D i : ℕ) (p : GadgetParams) (u m : ℕ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ CodeBit) → F),
  hasOppositePairs (fun j k => c (j, k)) → batchedBoxRep D i p u m
    (fun z : J × BlockCoordinate κ w → F =>
      indicator2 (∀ a b, sameActiveKey (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => paddedTensor κ (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y) fun _ y => pairedFlagCount y

variable {A c y t}
lemma constraints_of_product_ne_zero (h1 : HasSparseSupport A) {u σ} (h : localFactorProduct A c y t u σ ≠ 0) (j : J) :
    AdmissibleMask (c j (.inl true)) (fun k => u j (.inl k)) ∧
    (∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) ∧
    ∀ h c i, u j (.inl (.inr (h, c))) = 0 → σ j (h, ⟨c, i⟩) = 0 :=
  supportFunction h1 fun e => h (prod_eq_zero (mem_univ j) e)

lemma labeled_tensor_consistency_factor (h1 : HasSparseSupport A) (u σ Y) : taggedFactorProduct A paddedTensor c y t u σ Y * SupportedOnSelector intervalProjection2 em c u Y =
    indicator2 (hasOppositePairs c ∧ ∀ j, u j = u (partner2 c j)) * localFactorProduct A c y t u σ *
      ∏ κ, translateWitt paddedTensor c (fun j k => u j (.inl k)) σ κ (Y κ) * pairConsistencyIndicator (Y κ) := by
  by_cases h : localFactorProduct A c y t u σ = 0
  · simp [taggedFactorProduct, h]
  rw [taggedFactorProduct, SupportedOnSelector, prod_pair_consistency_indicators intervalProjection2 em fun j => ⟨(constraints_of_product_ne_zero h1 h j).1, (constraints_of_product_ne_zero h1 h j).2.1⟩,
    prod_mul_distrib]
  ring

lemma norm_mul_indicator_le {a : LaurentPoly} {r : ℝ} (h : norm2 D a ≤ r) (q : Prop) : norm2 D (a * indicator2 q) ≤ r := by
  rw [mul_comm]
  exact HeightTransfer2.norm_indicator_mul_le.trans h
lemma norm_prod_le_pow {I : Type} [Fintype I] {f : I → LaurentPoly} {n : ℕ} (h : ∀ j, norm2 D (f j) ≤ 2 ^ n) :
    norm2 D (∏ j, f j) ≤ 2 ^ (card I * n) :=
  HeightTransfer2.norm_prod_le_pow h

lemma product_range_and_norm_bound (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ norm2 D (A b y) ≤ 2 ^ (2 * s)) (u σ) :
    VarsInRange i (i + 1) (localFactorProduct A c y t u σ) ∧ norm2 D (localFactorProduct A c y t u σ) ≤ 2 ^ (card J * (2 * s)) := by
  have h j : VarsInRange i (i + 1) (squareInterp A (c j) (u j) (σ j) (y j) (t j)) ∧
      norm2 D (squareInterp A (c j) (u j) (σ j) (y j) (t j)) ≤ 2 ^ (2 * s) := by
    unfold squareInterp equalHalvesIndicator
    split_ifs
    · exact hA _ _
    · exact ⟨(hA _ _).1.mul (IsSign.indicator2 _).varsInRange, norm_mul_indicator_le (hA _ _).2 _⟩
    · rw [indicator_mul]
      exact ⟨(IsSign.indicator2 _).varsInRange, (norm_indicator_le_one _).trans (one_le_pow₀ one_le_two)⟩
  exact ⟨VarsInRange.abelianProd fun j _ => (h j).1, norm_prod_le_pow fun j => (h j).2⟩

lemma paired_product_batched_box_rep (h1 : HasSparseSupport A) (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ norm2 D (A b y) ≤ 2 ^ (2 * s))
    (h3 : HasLocalBoxRepresentations paddedTensor D (i + 1) p u m) (U : J → periodMatrix3 x w → F) (σ : J → TaggedSlotIndex x w → F) :
    batchedBoxRep D (i + 1) p (card (squareCoords x) * u) (card J * (2 * s) + card (squareCoords x) * m)
      (fun _ : Unit => indicator2 (hasOppositePairs c ∧ ∀ j, U j = U (partner2 c j)) * localFactorProduct A c y t U σ *
        indicator2 (∀ j, σ j = σ (partner2 c j)))
      (fun _ (Y : squareCoords x → MaskPayloadIndex J T x w → F) => indicator2 (hasOppositePairs c ∧ ∀ j, U j = U (partner2 c j)) * localFactorProduct A c y t U σ *
        ∏ κ, translateWitt paddedTensor c (fun j k => U j (.inl k)) σ κ (Y κ) * pairConsistencyIndicator (Y κ))
      fun _ Y b => ∑ κ, pairedFlagCount (Y κ) b := by
  by_cases h0 : indicator2 (hasOppositePairs c ∧ ∀ j, U j = U (partner2 c j)) * localFactorProduct A c y t U σ = 0
  · exact batched_box_rep_of_zero (fun _ => by rw [h0, zero_mul]) fun _ _ => by rw [h0, zero_mul]
  have hLeftSpec := of_indicator_ne_zero (left_ne_zero_of_mul h0)
  have hi := chosen_pairing_is_involution c hLeftSpec.1
  have z := constraints_of_product_ne_zero h1 (right_ne_zero_of_mul h0)
  have e j : (fun k => U j (.inl k)) = fun k => U (partner2 c j) (.inl k) := by rw [hLeftSpec.2 j]
  rw [bool_indicator_congr (paired_slots_eq_iff_same_key_eq hi (fun j => (z j).1) (fun j => (z j).2.2) e), ← prod_boolIndicator]
  exact batched_box_rep_mul_left (batchedBoxRep.abelianProd fun κ : squareCoords x => batched_box_rep_at (h3 κ.2 _ (slot_mask_pairing_consistency (L := Unit) hi
      (fun j => (z j).1) e κ).1) fun q => σ q.1 (κ.1, ⟨κ.2, q.2⟩)) _
    (fun _ => (IsSign.indicator2 _).varsInRange.mul ((product_range_and_norm_bound hA U σ).1.mono (Nat.zero_le _) le_rfl))
    fun _ => HeightTransfer2.norm_indicator_mul_le.trans (product_range_and_norm_bound hA U σ).2

lemma labeled_tensor_batched_box_rep (h1 : HasSparseSupport A) (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ norm2 D (A b y) ≤ 2 ^ (2 * s))
    (h3 : HasLocalBoxRepresentations paddedTensor D (i + 1) p u m) (v : J → periodMatrix3 x w ⊕ TaggedSlotIndex x w → F) :
    batchedBoxRep D (i + 1) p (card (squareCoords x) * u) (card J * (2 * s) + card (squareCoords x) * m)
      (fun _ : Unit => pairedRowProduct A c y t v)
      (fun _ Y => taggedFactorProduct A paddedTensor c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) Y *
        SupportedOnSelector intervalProjection2 em c (fun j k => v j (.inl k)) Y) fun _ Y b => ∑ κ, pairedFlagCount (Y κ) b := by
  refine (paired_product_batched_box_rep paddedTensor h1 hA h3 (fun j k => v j (.inl k)) fun j k => v j (.inr k)).congr
    (fun _ => ?_) fun _ _ => sum_congr rfl fun Y _ => congrArg _ (labeled_tensor_consistency_factor paddedTensor intervalProjection2 em h1 _ _ Y)
  simp only [pairedRowProduct, localFactorProduct, ← indicator_mul, funext_iff, Sum.forall, forall_and]
  ring

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
