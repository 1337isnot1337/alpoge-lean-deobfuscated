/- Reading edition
Row splitting, sparse support and independence on the true branch yield a batched
test for opposite pairs, equal data at equal active keys and matching halves.
-/

module

public import P.Auxiliary.P.PairingConsistencyForTaggedSlots
public import P.Auxiliary.B.BoxRepresentationAndConsistencyRules

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i : ℕ} {p : GadgetParams} {J CodeBit : Type} [Fintype J] [Fintype CodeBit] (A : FourVertexGadgets x w)

def HasRowSplitGadget (D i : ℕ) (p : GadgetParams) : Prop := ∀ (y : Bool → BlockCoordinate x w → F) t,
  IsSplitGadget D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st => ∑ a, indicator2 (IsSelectorCode a st) * ∑ m, ∑ θ, ∑ σ,
    ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev sideMaskIndex (b : Bool) : MaskAssignmentIndex x w ⊕ TaggedSlotIndex x w := .inl (.inl (.inl (.inl b)))
def pairedRowProduct (c : J → Bool ⊕ CodeBit → F) (y : J → BlockCoordinate x w → F) (t : J → Bool × BlockCoordinate x w → F) (v : J → MaskAssignmentIndex x w ⊕ TaggedSlotIndex x w → F) : LaurentPoly :=
  indicator2 (hasOppositePairs c) * (indicator2 (∀ j, v j = v (partner2 c j)) *
    ∏ j, rowGadgetEval A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma sum_selector_indicators_eq_elim {R : Type} {a : Bool ⊕ R → F} (h : selectorWeight a ≤ 1) (k : Bool → ℕ) :
    ∑ st : TriState, indicator2 ((fun c => if st = some c then 1 else 0) = k) * indicator2 (IsSelectorCode a st) =
      (indicator2 ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : LaurentPoly) := by
  obtain ⟨s, hs⟩ : ∃ s : TriState, ∀ c, a (.inl c) = 1 ↔ s = some c := by
    simp only [selectorWeight, weight_eq_sum_single_bit_encodings, Fintype.sum_bool] at h
    by_cases h0 : a (.inl false) = 1 <;> by_cases h1 : a (.inl true) = 1
    · simp [h0, h1] at h
    exacts [⟨some false, by simp [h0, h1]⟩, ⟨some true, by simp [h0, h1]⟩, ⟨none, by simp [h0, h1]⟩]
  have e : ∀ st, IsSelectorCode a st ↔ st = s := fun st => by
    refine ⟨fun o => ?_, fun o c => by rw [o, ← bool_indicator_congr (hs c), indicator_eq_one_self]⟩
    have o' : ∀ c, s = some c ↔ st = some c := fun c => by rw [← hs, o c, indicator_eq_one_iff]
    rcases st with _ | b
    · rcases s with _ | b
      exacts [rfl, (o' b).1 rfl]
    · exact ((o' b).2 rfl).symm
  simp only [e, hs, mul_comm _ (indicator2 (_ = s)), sum_indicator_eq_mul_right]

lemma batched_box_rep_equality (h0 : TrueBranchIndependent A) (h1 : HasSparseSupport A) (h2 : HasRowSplitGadget A D i p) (y y' : BlockCoordinate x w → F) (t t' : Bool × BlockCoordinate x w → F) :
    batchedBoxRep D i p 1 0 (fun _ : Unit => indicator2 (y = y') * equalHalvesIndicator t * equalHalvesIndicator t')
      (fun _ (v : MaskAssignmentIndex x w ⊕ TaggedSlotIndex x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) * equalHalvesIndicator t'))
      fun _ v c => if v (sideMaskIndex c) = 1 then 1 else 0 := by
  refine (batched_box_rep_mul_left (m' := 0) (batchedBoxRep.single_gadget fun _ : Unit => h2 (cond · y' y) t) (fun _ => equalHalvesIndicator t') (fun _ => (IsSign.indicator2 _).varsInRange)
    fun _ => by simpa [equalHalvesIndicator] using norm_indicator_le_one _).congr (fun _ => by simp only [equalHalvesIndicator, ← indicator_mul, cond]; ring) fun _ k => ?_
  simp only [sum_sum_elim, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond, h0 _ _ t' t]
  simp only [sum_comm (s := (univ : Finset TriState))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  by_cases z : A false (Sum.elim (Sum.elim (Sum.elim (Sum.elim a a') m) θ) (Sum.elim (Sum.elim y σ) t)) = 0
  · simp only [z, mul_zero, zero_mul, sum_const_zero]
  refine (congrArg (· * _) (sum_selector_indicators_eq_elim (h1 _ _ _ _ _ _ _ z).2.2.2.1 k).symm).trans ?_
  rw [sum_mul]
  exact sum_congr rfl fun st _ => by ring

lemma inactive_row_batched_box_rep (t : Bool × BlockCoordinate x w → F) : batchedBoxRep D i p 1 0 (fun _ : Unit => equalHalvesIndicator t)
    (fun _ (v : MaskAssignmentIndex x w ⊕ TaggedSlotIndex x w → F) => indicator2 ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * equalHalvesIndicator t)
    fun _ v c => if v (sideMaskIndex c) = 1 then 1 else 0 := by
  refine ((batchedBoxRep.const (f := fun _ : Unit => equalHalvesIndicator t) (m := 0) (fun _ => (IsSign.indicator2 _).varsInRange)
    fun _ => by simpa [equalHalvesIndicator] using norm_indicator_le_one _).mono zero_le_one le_rfl).congr (fun _ => rfl) fun _ k => ?_
  have e : ∀ v : MaskAssignmentIndex x w ⊕ TaggedSlotIndex x w → F, ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := fun v => by
    simp [funext_iff]
  simp only [e, mul_left_comm _ (indicator2 (_ = (0 : MaskAssignmentIndex x w ⊕ TaggedSlotIndex x w → F))), sum_indicator_eq_mul_right]
  simp

lemma paired_rows_batched_box_rep (h0 : TrueBranchIndependent A) (h1 : HasSparseSupport A) (h2 : HasRowSplitGadget A D i p) (c : J → Bool ⊕ CodeBit → F) (y : J → BlockCoordinate x w → F)
    (t : J → Bool × BlockCoordinate x w → F) :
    batchedBoxRep D i p (card J) 0 (fun _ : Unit => indicator2 (hasOppositePairs c ∧ ∀ i j, sameActiveKey c i j → ∀ k, y i k = y j k) * ∏ j, equalHalvesIndicator (t j))
      (fun _ => pairedRowProduct A c y t) fun _ v b => wt fun j => v j (sideMaskIndex b) * c j (.inl false) := by
  by_cases hWitness : hasOppositePairs c
  swap
  · exact batched_box_rep_of_zero (fun _ => by simp [hWitness]) fun _ _ => by simp [pairedRowProduct, hWitness]
  have h := chosen_pairing_is_involution c hWitness
  let f := fun j (v : MaskAssignmentIndex x w ⊕ TaggedSlotIndex x w → F) => rowGadgetEval A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  let g := fun j => indicator2 (c j (.inl true) = 1 → ∀ k, y j k = y (partner2 c j) k) * equalHalvesIndicator (t j)
  have one : ∀ j : {j // ActiveImpliesSideOne c j}, batchedBoxRep D i p 1 0 (fun _ : Unit => g j * if partner2 c j = j then 1 else g (partner2 c j))
      (fun _ v => f j v * if partner2 c j = j then 1 else f (partner2 c j) v)
      fun _ v b => if v (sideMaskIndex b) = 1 then 1 else 0 := fun ⟨j, a⟩ => by
    by_cases n : partner2 c j = j
    · simpa only [f, g, rowGadgetEval, n, fixed_point_inactive h n, ite_true, ite_false, mul_one, false_imp_iff, boolIndicator_true, one_mul]
        using inactive_row_batched_box_rep (t j)
    · have k := paired_activity_and_side_bits h n a
      refine (batched_box_rep_equality h0 h1 h2 (y j) (y (partner2 c j)) (t j) (t (partner2 c j))).congr (fun _ => ?_) fun _ _ => ?_
      · simp only [g, n, k, ite_false, true_imp_iff, (h j).1, ← funext_iff (f := y _)]
        by_cases e : y j = y (partner2 c j) <;> simp [e]
      · simp only [f, rowGadgetEval, n, k, ite_true, ite_false]
  refine batched_box_rep_congr_weight (n := fun _ v b => ∑ j : {j // ActiveImpliesSideOne c j}, if v j (sideMaskIndex b) = 1 then 1 else 0)
    (((batchedBoxRep.indexed_product one).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr (fun _ => ?_) fun _ k => ?_)
    fun _ v z => funext fun b => ?_
  · rw [bool_indicator_congr (and_iff_right hWitness), same_key_eq_iff_paired_eq h, ← prod_boolIndicator, ← prod_mul_distrib, prod_pair (pairing_involution_side_properties h)]
  · simp only [pairedRowProduct, hWitness, boolIndicator_true, one_mul]
    exact sum_invariant_assignments_eq_orbits (pairing_involution_side_properties h) (fun v : {j // ActiveImpliesSideOne c j} → MaskAssignmentIndex x w ⊕ TaggedSlotIndex x w → F =>
      indicator2 ((fun b => ∑ j, if v j (sideMaskIndex b) = 1 then 1 else 0) = k)) f
  · have z := fun j => (mask_support_of_ne_zero h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul z)) j
      (mem_univ _))).1.1
    rw [← sum_subtype (univ.filter (ActiveImpliesSideOne c)) (by simp) fun j => if v j (sideMaskIndex b) = 1 then 1 else 0, sum_filter,
      weight_eq_sum_single_bit_encodings]
    refine sum_congr rfl fun j _ => ?_
    by_cases a : v j (sideMaskIndex b) = 1
    · have := not_not.1 fun o => ne_one_iff_eq_zero.2 (congrFun (z j o) (.inl (.inl b))) a
      simp [a, ActiveImpliesSideOne, this]
    · simp [ne_one_iff_eq_zero.1 a]

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
