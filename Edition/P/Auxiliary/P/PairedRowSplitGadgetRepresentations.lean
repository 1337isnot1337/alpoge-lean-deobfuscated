/- Reading edition
Introduces a row-splitting gadget hypothesis and a paired-row product, then derives
batched box representations for Gaussian pairs, inactive rows, and full paired-row
products weighted by active flags.
-/

module

public import P.Auxiliary.T.TaggedPairConsistencyBasics
public import P.Auxiliary.B.BatchedBoxRepAndWeightLemmas
import P.Auxiliary.L.LocalExpansionForPermutationTensors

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
  IsSplitGadget D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, indicator2 (IsSelectorCode a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev sideMaskIndex (b : Bool) : periodMatrix3 x w ⊕ TaggedSlotIndex x w := .inl (.inl (.inl (.inl b)))
def pairedRowProduct (c : J → Bool ⊕ CodeBit → F) (y : J → BlockCoordinate x w → F) (t : J → Bool × BlockCoordinate x w → F)
    (v : J → periodMatrix3 x w ⊕ TaggedSlotIndex x w → F) : LaurentPoly :=
  indicator2 (hasOppositePairs c) * (indicator2 (∀ j, v j = v (partner2 c j)) *
    ∏ j, squareInterp A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma sum_selector_indicators_eq_elim {R : Type} {a : Bool ⊕ R → F} (h : hWitness a ≤ 1) (k : Bool → ℕ) :
    ∑ st : TriState, indicator2 ((fun c => if st = some c then 1 else 0) = k) * indicator2 (IsSelectorCode a st) =
      (indicator2 ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : LaurentPoly) := by
  obtain ⟨s, hs⟩ := HeightTransfer2.exists_unique_flag_state (a := Sum.elim (fun c => a (.inl c)) Empty.elim) h
  have hs' : ∀ st, IsSelectorCode a st ↔ st = s := hs
  simp only [hs', mul_comm _ (indicator2 (_ = s)), sum_indicator_eq_mul_right, (hs' s).2 rfl _, indicator_eq_one_iff]

lemma batched_box_rep_equality (h0 : TrueBranchIndependent A) (h1 : HasSparseSupport A) (h2 : HasRowSplitGadget A D i p) (y y' : BlockCoordinate x w → F)
    (t t' : Bool × BlockCoordinate x w → F) :
    batchedBoxRep D i p 1 0 (fun _ : Unit => indicator2 (y = y') * equalHalvesIndicator t * equalHalvesIndicator t')
      (fun _ (v : periodMatrix3 x w ⊕ TaggedSlotIndex x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) *
          equalHalvesIndicator t'))
      fun _ v c => if v (sideMaskIndex c) = 1 then 1 else 0 := by
  refine (batched_box_rep_mul_left (m' := 0) (batchedBoxRep.one2 fun _ => h2 (fun b => cond b y' y) t) (fun _ => equalHalvesIndicator t')
    (fun _ => (IsSign.indicator2 _).varsInRange) fun _ => (norm_indicator_le_one _).trans (by simp)).congr
    (fun _ => by simp only [← indicator_mul, cond_false, cond_true, equalHalvesIndicator]; ring) fun _ k => ?_
  conv_lhs => rw [sum_sum_elim, sum_sum_elim, sum_sum_elim]
  simp only [sideMaskIndex, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond_true, cond_false,
    sum_comm (s := (univ : Finset TriState))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  rw [h0 _ _ t' t]
  by_cases ha : hWitness a ≤ 1
  · erw [← sum_selector_indicators_eq_elim ha k, sum_mul]
    exact sum_congr rfl fun st _ => by ring
  · rw [not_not.1 (mt (fun h => (h1 false a m θ y σ t h).2.2.2.1) ha)]
    simp

lemma inactive_row_batched_box_rep (t : Bool × BlockCoordinate x w → F) : batchedBoxRep D i p 1 0 (fun _ : Unit => equalHalvesIndicator t)
    (fun _ (v : periodMatrix3 x w ⊕ TaggedSlotIndex x w → F) =>
      indicator2 ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * equalHalvesIndicator t)
    fun _ v c => if v (sideMaskIndex c) = 1 then 1 else 0 := by
  have z (v : periodMatrix3 x w ⊕ TaggedSlotIndex x w → F) :
      ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := by
    simp only [funext_iff, Pi.zero_apply, Sum.forall (α := periodMatrix3 x w) (β := TaggedSlotIndex x w)]
  refine ((batchedBoxRep.const (f := fun _ : Unit => equalHalvesIndicator t) (m := 0) (fun _ => (IsSign.indicator2 _).varsInRange)
    fun _ => (norm_indicator_le_one _).trans (by simp)).mono zero_le_one le_rfl).congr (fun _ => rfl)
    fun _ k => ?_
  simp only [bool_indicator_congr (z _), mul_left_comm _ (indicator2 (_ = (0 : periodMatrix3 x w ⊕ TaggedSlotIndex x w → F))), sum_indicator_eq_mul_right]
  simp [sideMaskIndex]

lemma paired_rows_batched_box_rep (h0 : TrueBranchIndependent A) (h1 : HasSparseSupport A) (h2 : HasRowSplitGadget A D i p) (c : J → Bool ⊕ CodeBit → F)
    (y : J → BlockCoordinate x w → F) (t : J → Bool × BlockCoordinate x w → F) :
    batchedBoxRep D i p (card J) 0
      (fun _ : Unit => indicator2 (hasOppositePairs c ∧ ∀ i j, sameActiveKey c i j → ∀ k, y i k = y j k) * ∏ j, equalHalvesIndicator (t j))
      (fun _ => pairedRowProduct A c y t) fun _ v b => wt fun j => v j (sideMaskIndex b) * c j (.inl false) := by
  by_cases hV : hasOppositePairs c
  swap
  · exact batched_box_rep_of_zero (fun _ => by simp [hV]) fun _ _ => by simp [pairedRowProduct, hV]
  have hπ := chosen_pairing_is_involution c hV
  have pair (j : {j // DegreeCompatible c j}) : batchedBoxRep D i p 1 0
      (fun _ : Unit => if partner2 c j = j then equalHalvesIndicator (t j) else
        indicator2 (y j = y (partner2 c j)) * equalHalvesIndicator (t j) * equalHalvesIndicator (t (partner2 c j)))
      (fun _ (v : periodMatrix3 x w ⊕ TaggedSlotIndex x w → F) =>
        squareInterp A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j) *
          if partner2 c j = j then 1 else squareInterp A (c (partner2 c j)) (fun k => v (.inl k))
            (fun k => v (.inr k)) (y (partner2 c j)) (t (partner2 c j)))
      fun _ v b => if v (sideMaskIndex b) = 1 then 1 else 0 := by
    by_cases n : partner2 c j = j
    · exact (inactive_row_batched_box_rep (t j)).congr (fun _ => if_pos n) fun _ k => sum_congr rfl fun v _ => by
        simp [squareInterp, n, fixed_point_inactive hπ n]
    · obtain ⟨a1, a2, a3, hPartnerAux⟩ := paired_activity_and_side_bits hπ n j.2
      exact (batched_box_rep_equality h0 h1 h2 (y j) (y (partner2 c j)) (t j) (t (partner2 c j))).congr (fun _ => if_neg n)
        fun _ k => sum_congr rfl fun v _ => by simp [squareInterp, n, a1, a2, a3, hPartnerAux]
  refine batched_box_rep_congr_weight (n := fun _ v b => ∑ j : {j // DegreeCompatible c j}, if v j (sideMaskIndex b) = 1 then 1 else 0)
    (((batchedBoxRep.abelianProd pair).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr
      (fun _ => ?_) fun _ k => ?_) ?_
  · rw [bool_indicator_congr (and_iff_right hV), bool_indicator_congr (same_key_eq_iff_paired_eq hπ y), ← prod_boolIndicator, ← prod_mul_distrib,
      prod_pair (pairing_involution_side_properties hπ)]
    refine prod_congr rfl fun j _ => ?_
    by_cases n : partner2 c j = j
    · simp [n, fixed_point_inactive hπ n]
    · obtain ⟨a1, -, a3, -⟩ := paired_activity_and_side_bits hπ n j.2
      have e k : y (partner2 c j) k = y j k ↔ y j k = y (partner2 c j) k := eq_comm
      simp only [if_neg n, (hπ j.1).1, a1, a3, eq_self_iff_true, true_implies, e, funext_iff]
      rw [mul_mul_mul_comm, indicator_mul, and_self, mul_assoc]
  · simp only [pairedRowProduct, bool_indicator_of_true hV, one_mul]
    exact sum_invariant_assignments_eq_orbits (pairing_involution_side_properties hπ) (fun (u : _ → _ → F) =>
        indicator2 ((fun b => ∑ j, if u j (sideMaskIndex b) = 1 then 1 else 0) = k))
      fun j v => squareInterp A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  · intro _ v hF
    ext b
    unfold pairedRowProduct at hF
    rw [weight_eq_sum_single_bit_encodings, ← sum_subtype (univ.filter (DegreeCompatible c)) (by simp)
      fun j => if v j (sideMaskIndex b) = 1 then 1 else 0, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    have mk := (supportFunction h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul hF)) j
      (mem_univ _))).1
    rcases zmod2_eq_zero_or_one (v j (sideMaskIndex b)) with e | e
    · simp [e]
    · have act : c j (.inl true) = 1 := not_not.1 fun o =>
        one_ne_zero (e.symm.trans (congrFun (mk.1 o) (.inl (.inl b))))
      rcases zmod2_eq_zero_or_one (c j (.inl false)) with r | r <;> simp [e, r, DegreeCompatible, act]

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
