/- Reading edition
Encodes TriState choices via one-hot maps on Bool ⊕ Unit and, for nonempty H, 2 ≤ z,
family-admissible A and total activeChoiceLoad ≤ z, builds a HasLinkedLocalExpansion
for products of permutationContraction via load and badLocus bounds.
-/

module

public import P.Auxiliary.B.BlockOffsetConcatenation

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace OneHotPermutationExpansion

def decodeChoice : Bool ⊕ Unit → TriState := Sum.elim some fun _ => none
def IsOneHot (b : Bool ⊕ Unit → F) : Prop := ∃ s, ∀ t, b t = 1 ↔ t = s
def encodedChoiceFactor (act : Prop) (g : TriState → LaurentPoly) (b : Bool ⊕ Unit → F) : LaurentPoly :=
  indicator2 ((act → IsOneHot b) ∧ (¬ act → ∀ t, b t ≠ 1)) * ∏ t, if act ∧ b t = 1 then g (decodeChoice t) else 1

lemma encoded_factor_zero_of_both_bits (act : Prop) (g : TriState → LaurentPoly) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : encodedChoiceFactor act g b = 0 := by
  rw [encodedChoiceFactor, bool_indicator_of_false, zero_mul]
  rintro ⟨h, h'⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h ha
    simpa using ((hs _).1 h0).trans ((hs _).1 h1).symm
  · exact h' ha _ h0

lemma conditional_eq_sum_encoded_factors (act : Prop) (g : TriState → LaurentPoly) (s : TriState) : (if act then g s else indicator2 (s = none)) =
    ∑ b : Bool ⊕ Unit → F, indicator2 (∀ c, b (.inl c) = indicator2 (s = some c)) * encodedChoiceFactor act g b := by
  have two : ∀ Φ : (Unit → F) → LaurentPoly, ∑ v, Φ v = Φ (fun _ => 0) + Φ fun _ => 1 := fun Φ => by
    rw [← (Equiv.funUnique Unit F).symm.sum_comp]
    exact Fin.sum_univ_two fun a : F => Φ fun _ => a
  rw [sum_sum_type_fun]
  simp only [Sum.elim_inl, ← funext_iff, ← mul_sum, sum_indicator_eq_mul_right]
  rw [two]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [encodedChoiceFactor, IsOneHot, ha, decodeChoice, Fintype.prod_sum_type, indicator_eq_ite]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : LocalFunctionFamily}

abbrev ChoiceSlotIndex (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def activeChoiceLoad (β ld r : ℕ) (b : ChoiceSlotIndex z H → F) (i : ChoiceSlotIndex z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then translationEdgeArity (card H) β ld (decodeChoice i.2) else 0
def activeBoolBitCount (r : ℕ) (b : ChoiceSlotIndex z H → F) : ℕ := countSatisfying fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

lemma count_prefix_triples_le (T : Type) [Fintype T] : countSatisfying (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  have : countSatisfying (fun i : Fin z => i < r) ≤ r := by simp [count_eq_card_filter, Fin.card_filter_val_lt]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  simp only [count_eq_sum_indicator, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

lemma active_bool_bit_count_le (b : ChoiceSlotIndex z H → F) : activeBoolBitCount r b ≤ r * card H * 2 :=
  (count_mono2 fun _ h => h.1).trans ((count_prefix_triples_le Bool).trans_eq (by simp))

lemma sum_load_le_of_active_bit_count (b : ChoiceSlotIndex z H → F) :
    ∑ i, activeChoiceLoad β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * activeBoolBitCount r b := by
  have e : ∑ i, activeChoiceLoad β ld r b i = ∑ p : (Fin z × H) × Bool, activeChoiceLoad β ld r b (p.1, .inl p.2) +
      ∑ p : (Fin z × H) × Unit, activeChoiceLoad β ld r b (p.1, .inr p.2) := by
    simp only [Fintype.sum_prod_type (α₁ := Fin z × H), Fintype.sum_sum_type, sum_add_distrib]
  rw [e, add_comm]
  refine add_le_add (le_trans ?_ (Nat.mul_le_mul_right _
    ((count_prefix_triples_le (z := z) (H := H) (r := r) Unit).trans_eq (by simp)))) (le_of_eq ?_)
  · rw [count_eq_sum_indicator, sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [activeChoiceLoad]
    split_ifs with h h'
    exacts [(one_mul _).ge, absurd h.1 h', zero_le, zero_le]
  · rw [activeBoolBitCount, count_eq_sum_indicator, mul_sum]
    exact sum_congr rfl fun p _ => by simp [activeChoiceLoad, decodeChoice, translationEdgeArity]

lemma sum_active_choice_load_le (b : ChoiceSlotIndex z H → F) : ∑ i, activeChoiceLoad β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r :=
  (sum_load_le_of_active_bit_count b).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (active_bool_bit_count_le b)) _).trans_eq (by ring))

def incidentEdge (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma exists_endpoint_incident_edge (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, permutationEdgeEndpoint fl (incidentEdge fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  exacts [⟨false, rfl⟩, ⟨true, by simp [permutationEdgeEndpoint, incidentEdge]⟩]

def permutationContraction (fl : G → Equiv.Perm H) (A : TranslationFactorFamily 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : TriState) : LaurentPoly :=
  ∑ θ : H × G → Fin (translationEdgeArity (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (incidentEdge fl v q.1) q.2)

def badLocus (r : ℕ) (b : ChoiceSlotIndex z H → F) : Option (Fin z × H) → Prop
  | none => #{i : ChoiceSlotIndex z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ IsOneHot fun t => b (j, t)

lemma bad_locus_count_le (b : ChoiceSlotIndex z H → F) : countSatisfying (badLocus r b) ≤ 1 + r * card H := by
  rw [count_eq_sum_indicator, Fintype.sum_option]
  refine add_le_add (by split_ifs <;> simp) ?_
  rw [← count_eq_sum_indicator fun j => badLocus r b (some j)]
  refine (count_le_of_surjective_on (q := fun p : (Fin z × H) × Unit => p.1.1 < r) Prod.fst fun j h => ⟨(j, ()), h.1, rfl⟩).trans ?_
  simpa using count_prefix_triples_le (z := z) (H := H) (r := r) Unit

lemma no_bad_locus_iff_valid_choices (b : ChoiceSlotIndex z H → F) : (∀ i, ¬ badLocus r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → IsOneHot fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  simp only [Option.forall, badLocus, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_const, not_and,
    forall_and]
  exact ⟨fun h => ⟨h.2, fun j hj t => h.1 (x := (j, t)) hj⟩, fun h => ⟨fun i hi => h.2 i.1 hi i.2, h.1⟩⟩

variable [Fact (2 ≤ z)]
def choiceLocalFactor (fl : G → Equiv.Perm H) (A : H → TranslationFactorFamily 𝓦.W H G β ld) (slotLabel : H → Fin z × H → Bool × Fin β → Λ)
    (r : ℕ) (b : ChoiceSlotIndex z H → F) (v : H) (c : ChoiceSlotIndex z H ⊕ Option (Fin z × H)) : (Λ ⊕ (H × G) × Fin z → 𝓦.W) → LaurentPoly :=
  c.elim (fun i => shiftedBlockOp (incidentEdge fl) (fun v w => A i.1.2 (decodeChoice i.2) v fun l => w (l.map (slotLabel v i.1) id))
    (i.1.1 < r ∧ b i = 1) (blockOffset (activeChoiceLoad β ld r b) i) v) fun i _ => indicator2 (¬ badLocus r b i)

lemma encoded_product_linked_expansion [Nonempty H] (fl : G → Equiv.Perm H) (A : H → TranslationFactorFamily 𝓦.W H G β ld) (hA : ∀ q s v, 𝓦.AdmissibleAt _ (A q s v))
    (slotLabel : H → Fin z × H → Bool × Fin β → Λ) (b : ChoiceSlotIndex z H → F) (hz : ∑ i, activeChoiceLoad β ld r b i ≤ z) :
    HasLinkedLocalExpansion (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * (r + 1)) (permutationEdgeEndpoint fl)
      (fun _ => ∑ i, activeChoiceLoad β ld r b i)
      (fun x => ∏ j : Fin z × H, encodedChoiceFactor (j.1 < r) (permutationContraction fl (A j.2) fun v t => x v (slotLabel v j t)) fun t => b (j, t))
      (id : (H × G) × Fin z → _) (fun v s => (∃ c, permutationEdgeEndpoint fl s.1 c = v) ∧ s.2 < ∑ i, activeChoiceLoad β ld r b i)
      (choiceLocalFactor fl A slotLabel r b) := by
  obtain ⟨h1, h2, h3⟩ := HasLinkedLocalExpansion.guard (concat_gadget_of_blocks (Λ := Λ) (incidentEdge fl) (exists_endpoint_incident_edge fl) (fun i : ChoiceSlotIndex z H => i.1.1 < r ∧ b i = 1)
    (fun i => translationEdgeArity (card H) β ld (decodeChoice i.2)) (fun i v w => A i.1.2 (decodeChoice i.2) v fun l => w (l.map (slotLabel v i.1) id))
    (fun i v => LocalFunctionFamily.comp (hA ..) _) (wd := activeChoiceLoad β ld r b) (fun i => by rw [activeChoiceLoad]; congr) rfl hz) (badLocus r b)
  refine ⟨h1, h2.trans ?_, fun x => Eq.trans ?_ (h3 x)⟩
  · have hPrefixOnesBound : countSatisfying (fun i : ChoiceSlotIndex z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 :=
      (count_mono2 fun _ h => h.1).trans ((count_prefix_triples_le _).trans_eq (by simp))
    have hCardMulBound := Nat.mul_le_mul_left (card H * card G) (sum_active_choice_load_le (β := β) (ld := ld) (r := r) b)
    have hCountBound := bad_locus_count_le (r := r) b
    rw [← mul_add, mul_assoc, Fintype.card_prod]
    refine Nat.mul_le_mul_left _ ?_
    generalize card H * (ld + 1 + 4 * β * card H) = L at *
    nlinarith [Nat.zero_le (card H * card G * L)]
  · have e : ∀ (j : Fin z × H) (v : H) (m : ℕ) (θ : (Bool × G) × Fin m → 𝓦.W),
        (fun l => Sum.elim (x v) θ (Sum.map (slotLabel v j) id l)) = Sum.elim (fun t => x v (slotLabel v j t)) θ :=
      fun j v m θ => by ext (l | l) <;> rfl
    simp only [encodedChoiceFactor, prod_mul_distrib, prod_boolIndicator, no_bad_locus_iff_valid_choices, e, permutationContraction, Fintype.prod_prod_type (α₁ := Fin z × H)]
    congr!

end OneHotPermutationExpansion

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
