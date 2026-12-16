/- Reading edition
Defines a one-hot choice gadget on three-valued selectors and evaluates it in every
activity case. Bounds active loads by counted bits and shows a guarded product of choices
admits a linked local expansion.
-/

module
public import P.Auxiliary.O.OffsetPackingOfLocalSlots

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FiniteGroupSums

def decodeChoice : Bool ⊕ Unit → TriState := Sum.elim some fun _ => none
def IsOneHot (b : Bool ⊕ Unit → F) : Prop := ∃ s, ∀ t, b t = 1 ↔ t = s
def centeredMatrixOfCode (act : Prop) (g : TriState → LaurentPoly) (b : Bool ⊕ Unit → F) : LaurentPoly :=
  indicator2 ((act → IsOneHot b) ∧ (¬ act → ∀ t, b t ≠ 1)) * ∏ t, if act ∧ b t = 1 then g (decodeChoice t) else 1

private lemma choice_gadget_eq_of_one_hot {act : Prop} (ha : act) (g : TriState → LaurentPoly) {b : Bool ⊕ Unit → F} (s : Bool ⊕ Unit)
    (hb : ∀ t, b t = 1 ↔ t = s) : centeredMatrixOfCode act g b = g (decodeChoice s) := by
  unfold centeredMatrixOfCode
  rw [bool_indicator_of_true ⟨fun _ => ⟨s, hb⟩, fun h => absurd ha h⟩, one_mul,
    prod_eq_single s (fun t _ ht => by simp [(hb t).not.2 ht]) (by simp)]
  simp [ha, (hb s).2 rfl]

private lemma choice_gadget_eq_zero_of_active_empty {act : Prop} (ha : act) (g : TriState → LaurentPoly) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : centeredMatrixOfCode act g b = 0 := by
  unfold centeredMatrixOfCode
  rw [bool_indicator_of_false, zero_mul]
  rintro ⟨h, -⟩
  obtain ⟨s, hs⟩ := h ha
  exact hb s ((hs s).2 rfl)

private lemma choice_gadget_eq_one_of_inactive_empty {act : Prop} (ha : ¬ act) (g : TriState → LaurentPoly) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : centeredMatrixOfCode act g b = 1 := by
  unfold centeredMatrixOfCode
  rw [bool_indicator_of_true ⟨fun h => absurd h ha, fun _ => hb⟩, one_mul]
  simp [ha]

private lemma choice_gadget_eq_zero_of_inactive_set {act : Prop} (ha : ¬ act) (g : TriState → LaurentPoly) {b : Bool ⊕ Unit → F} (t : Bool ⊕ Unit)
    (hb : b t = 1) : centeredMatrixOfCode act g b = 0 := by
  unfold centeredMatrixOfCode
  rw [bool_indicator_of_false fun h => h.2 ha t hb, zero_mul]

private lemma choice_gadget_eq_zero_of_two_set (act : Prop) (g : TriState → LaurentPoly) {b : Bool ⊕ Unit → F} {t t' : Bool ⊕ Unit} (ht : t ≠ t')
    (h : b t = 1) (h' : b t' = 1) : centeredMatrixOfCode act g b = 0 := by
  unfold centeredMatrixOfCode
  rw [bool_indicator_of_false, zero_mul]
  rintro ⟨h2, h3⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h2 ha
    exact ht (((hs _).1 h).trans ((hs _).1 h').symm)
  · exact h3 ha _ h

lemma encoded_factor_zero_of_both_bits (act : Prop) (g : TriState → LaurentPoly) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : centeredMatrixOfCode act g b = 0 := by
  exact choice_gadget_eq_zero_of_two_set act g (by simp) h0 h1

lemma conditional_eq_sum_encoded_factors (act : Prop) (g : TriState → LaurentPoly) (s : TriState) : (if act then g s else indicator2 (s = none)) =
    ∑ b : Bool ⊕ Unit → F, indicator2 (∀ c, b (.inl c) = indicator2 (s = some c)) * centeredMatrixOfCode act g b := by
  rw [sum_sum_type_fun]
  simp only [Sum.elim_inl]
  simp_rw [show ∀ u : Bool → F, (indicator2 (∀ c, u c = indicator2 (s = some c)) : LaurentPoly) = indicator2 (u = fun c => indicator2 (s = some c))
    from fun u => bool_indicator_congr funext_iff.symm, ← mul_sum, sum_indicator_eq_mul_right]
  have hZeroFunNeOneFun : (fun _ => 0 : Unit → F) ≠ fun _ => 1 := fun h => by simpa using congrFun h ()
  rw [Fintype.sum_eq_add _ _ hZeroFunNeOneFun fun v hVNeZero => by
    exfalso
    have : v () = 0 ∨ v () = 1 := by generalize v () = y; fin_cases y; exacts [Or.inl rfl, Or.inr rfl]
    rcases this with h | h
    · exact hVNeZero.1 (funext fun u => by cases u; exact h)
    · exact hVNeZero.2 (funext fun u => by cases u; exact h)]
  by_cases ha : act <;> rcases s with _ | c
  · rw [choice_gadget_eq_zero_of_active_empty ha g (by rintro ((_ | _) | _) <;> simp [indicator2]),
      choice_gadget_eq_of_one_hot ha g (.inr ()) (by rintro ((_ | _) | _) <;> simp [indicator2]), zero_add]
    simp [ha, decodeChoice]
  · rw [choice_gadget_eq_of_one_hot ha g (.inl c) (by rintro ((_ | _) | _) <;> cases c <;> simp [indicator2]),
      choice_gadget_eq_zero_of_two_set act g (t := .inl c) (t' := .inr ()) (by simp) (by simp [indicator2]) (by simp), add_zero]
    simp [ha, decodeChoice]
  · rw [choice_gadget_eq_one_of_inactive_empty ha g (by rintro ((_ | _) | _) <;> simp [indicator2]),
      choice_gadget_eq_zero_of_inactive_set ha g (.inr ()) (by simp), add_zero]
    simp [ha, indicator2]
  · rw [choice_gadget_eq_zero_of_inactive_set ha g (.inl c) (by simp [indicator2]), choice_gadget_eq_zero_of_inactive_set ha g (.inl c) (by simp [indicator2]), add_zero]
    simp [ha, indicator2]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : LocalFunctionFamily}

abbrev UniformBounds2 (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def activeChoiceLoad (β ld r : ℕ) (b : UniformBounds2 z H → F) (i : UniformBounds2 z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then translationEdgeArity (card H) β ld (decodeChoice i.2) else 0
def activeBoolBitCount (r : ℕ) (b : UniformBounds2 z H → F) : ℕ := countSatisfying fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

private lemma card_fin_lt_le : #{i : Fin z | (i : ℕ) < r} ≤ r := by
  calc #{i : Fin z | (i : ℕ) < r} ≤ #(range r) :=
        card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => by simp at hi ⊢; exact hi)
          fun a _ b _ h => Fin.ext h
    _ = r := card_range r

lemma count_prefix_triples_le (T : Type) [Fintype T] : countSatisfying (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  unfold countSatisfying
  refine (congrArg card (?_ : _ = ((univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H)) ×ˢ
    (univ : Finset T))).le.trans ?_
  · ext p; simp
  rw [card_product, card_product, card_univ, card_univ]
  gcongr
  exact card_fin_lt_le

lemma active_bool_bit_count_le (b : UniformBounds2 z H → F) : activeBoolBitCount r b ≤ r * card H * 2 := by
  refine le_trans ?_ ((count_prefix_triples_le (z := z) (H := H) (r := r) Bool).trans (by simp))
  exact card_le_card fun p hp => by simp at hp ⊢; exact hp.1

lemma sum_load_le_of_active_bit_count (b : UniformBounds2 z H → F) :
    ∑ i, activeChoiceLoad β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * activeBoolBitCount r b := by
  have hA : ∑ j : Fin z × H, ∑ c : Bool, activeChoiceLoad β ld r b (j, .inl c) = 2 * β * card H * activeBoolBitCount r b := by
    rw [← Fintype.sum_prod_type', activeBoolBitCount, countSatisfying, card_filter, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold activeChoiceLoad
    split_ifs <;> simp [decodeChoice, translationEdgeArity]
  have hB : ∑ j : Fin z × H, activeChoiceLoad β ld r b (j, .inr ()) ≤ r * card H * (ld + 1) := by
    calc _ ≤ ∑ j : Fin z × H, if (j.1 : ℕ) < r then ld + 1 else 0 := sum_le_sum fun j _ => by
            unfold activeChoiceLoad; split_ifs <;> simp_all [decodeChoice, translationEdgeArity]
      _ = #{j : Fin z × H | (j.1 : ℕ) < r} * (ld + 1) := by rw [card_filter, sum_mul]; simp
      _ ≤ _ := by
        gcongr
        refine (congrArg card (?_ : _ = (univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H))).le.trans ?_
        · ext p; simp
        rw [card_product, card_univ]; gcongr; exact card_fin_lt_le
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, sum_add_distrib]
  rw [hA, add_comm]
  exact Nat.add_le_add_right hB _

lemma sum_active_choice_load_le (b : UniformBounds2 z H → F) : ∑ i, activeChoiceLoad β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r := by
  calc _ ≤ _ := sum_load_le_of_active_bit_count b
    _ ≤ r * card H * (ld + 1) + 2 * β * card H * (r * card H * 2) := by gcongr; exact active_bool_bit_count_le b
    _ = _ := by ring

def incidentEdge (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma exists_endpoint_incident_edge (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, permutationEdgeEndpoint fl (incidentEdge fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  · exact ⟨false, rfl⟩
  · exact ⟨true, by simp [permutationEdgeEndpoint, incidentEdge]⟩

def permutationContraction (fl : G → Equiv.Perm H) (A : TranslationFactorFamily 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : TriState) : LaurentPoly :=
  ∑ θ : H × G → Fin (translationEdgeArity (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (incidentEdge fl v q.1) q.2)

def HasBlockViolation (r : ℕ) (b : UniformBounds2 z H → F) : Option (Fin z × H) → Prop
  | none => #{i : UniformBounds2 z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ IsOneHot fun t => b (j, t)

lemma bad_locus_count_le (b : UniformBounds2 z H → F) : countSatisfying (HasBlockViolation r b) ≤ 1 + r * card H := by
  unfold countSatisfying
  rw [card_filter, Fintype.sum_option]
  have h2 : ∑ a : Fin z × H, (if HasBlockViolation r b (some a) then 1 else 0) ≤ r * card H := by
    rw [← card_filter]
    calc _ ≤ #((univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H)) :=
          card_le_card (by
            intro a ha
            rw [mem_filter] at ha
            simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
            exact ha.2.1)
      _ ≤ _ := by rw [card_product, card_univ]; gcongr; exact card_fin_lt_le
  have h1 : (if HasBlockViolation r b none then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

lemma no_bad_locus_iff_valid_choices (b : UniformBounds2 z H → F) : (∀ i, ¬ HasBlockViolation r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → IsOneHot fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  rw [Option.forall]
  simp only [HasBlockViolation, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_and]
  constructor
  · rintro ⟨h0, h1⟩ j
    exact ⟨h1 j, fun hj t => h0 (x := (j, t)) hj⟩
  · intro h
    exact ⟨fun i hi => (h i.1).2 hi i.2, fun j hj => (h j).1 hj⟩

variable [Fact (2 ≤ z)]
def choiceLocalFactor (fl : G → Equiv.Perm H) (A : H → TranslationFactorFamily 𝓦.W H G β ld) (slotLabel : H → Fin z × H → Bool × Fin β → Λ)
    (r : ℕ) (b : UniformBounds2 z H → F) (v : H) (c : UniformBounds2 z H ⊕ Option (Fin z × H)) : (Λ ⊕ (H × G) × Fin z → 𝓦.W) → LaurentPoly :=
  c.elim (fun i => shiftedBlockOp (incidentEdge fl) (fun v w => A i.1.2 (decodeChoice i.2) v fun l => w (l.map (slotLabel v i.1) id))
    (i.1.1 < r ∧ b i = 1) (agreeOff (activeChoiceLoad β ld r b) i) v) fun i _ => indicator2 (¬ HasBlockViolation r b i)

lemma encoded_product_linked_expansion [Nonempty H] (fl : G → Equiv.Perm H) (A : H → TranslationFactorFamily 𝓦.W H G β ld) (hA : ∀ q s v, 𝓦.FieldInequalityAt _ (A q s v))
    (slotLabel : H → Fin z × H → Bool × Fin β → Λ) (b : UniformBounds2 z H → F) (hz : ∑ i, activeChoiceLoad β ld r b i ≤ z) :
    HasLinkedLocalExpansion (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * (r + 1)) (permutationEdgeEndpoint fl)
      (fun _ => ∑ i, activeChoiceLoad β ld r b i)
      (fun x => ∏ j : Fin z × H, centeredMatrixOfCode (j.1 < r) (permutationContraction fl (A j.2) fun v t => x v (slotLabel v j t)) fun t => b (j, t))
      (id : (H × G) × Fin z → _) (fun v s => (∃ c, permutationEdgeEndpoint fl s.1 c = v) ∧ s.2 < ∑ i, activeChoiceLoad β ld r b i)
      (choiceLocalFactor fl A slotLabel r b) := by
  obtain ⟨h1, h2, h3⟩ := HasLinkedLocalExpansion.guard (concat_gadget_of_blocks (incidentEdge fl) (exists_endpoint_incident_edge fl) (fun i : UniformBounds2 z H => i.1.1 < r ∧ b i = 1)
    (fun i => translationEdgeArity (card H) β ld (decodeChoice i.2)) (fun i v w => A i.1.2 (decodeChoice i.2) v fun l => w (l.map (slotLabel v i.1) id))
    (fun i v => LocalFunctionFamily.comp (hA _ _ v) _) (wd := activeChoiceLoad β ld r b) (fun i => by unfold activeChoiceLoad; split_ifs <;> rfl) rfl hz) (HasBlockViolation r b)
  refine ⟨h1, h2.trans ?_, fun x => (?_ : _ = _).trans (h3 x)⟩
  · have e1 := sum_active_choice_load_le (β := β) (ld := ld) (r := r) b
    have e2 : countSatisfying (fun i : UniformBounds2 z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 := by
      refine le_trans ?_ ((count_prefix_triples_le (z := z) (H := H) (r := r) (Bool ⊕ Unit)).trans (by simp))
      unfold countSatisfying
      exact card_le_card (by intro p hp; simp at hp ⊢; exact hp.1)
    have hCardEstimate := bad_locus_count_le (r := r) b
    rw [Fintype.card_prod]
    calc _ ≤ card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H) * r) + r * card H * 3) +
          card H * (1 + r * card H) := by gcongr
      _ ≤ _ := le_of_le_of_eq (Nat.le_add_right _ (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H))) +
          4 * card H * card H + card H * r)) (by ring)
  · simp only [centeredMatrixOfCode, prod_mul_distrib, prod_boolIndicator]
    rw [← no_bad_locus_iff_valid_choices, ← Fintype.prod_prod_type']
    congr 1
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · unfold permutationContraction
      refine sum_congr rfl fun θ _ => prod_congr rfl fun v _ => ?_
      congr 1
      funext l
      rcases l with _ | _ <;> rfl
    · rfl

end FiniteGroupSums

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
