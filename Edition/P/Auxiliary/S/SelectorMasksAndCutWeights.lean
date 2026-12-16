/- Reading edition
Develops Boolean indicators, selector masks with their weights, supported-on-selector
conditions, representative-or-zero sums over injective masks, and cut-out weight lemmas
for sums and for variables restricted to one side.
-/

module
public import P.Auxiliary.S.SelectorGadgetSpecificationsPart2
public import P.Auxiliary.B.BoundedRepresentationClosure

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma bool_indicator_eq_one_iff {p : Prop} : (indicator2 p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [indicator2, h]
lemma bool_indicator_eq_zero_iff {p : Prop} : (indicator2 p : F) = 0 ↔ ¬ p := by
  by_cases h : p <;> simp [indicator2, h]

def selectorMask (t : TriState) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => indicator2 (t = some c)) fun r => indicator2 (∃ j, e j = r)

lemma selector_mask_code_iff {t t' : TriState} {e : J → R} : IsSelectorCode (selectorMask t e) t' ↔ t = t' := by
  simp only [IsSelectorCode, selectorMask, Sum.elim_inl]
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  have h1 := h false
  have h2 := h true
  rcases t with _ | _ | _ <;> rcases t' with _ | _ | _ <;> simp_all [indicator2]
lemma selector_state_eq_of_mask_eq {J' : Type} {t t' : TriState} {e : J → R} {e' : J' → R} (h : selectorMask t e = selectorMask t' e') : t = t' := by
  exact (selector_mask_code_iff.1 (h ▸ (selector_mask_code_iff.2 rfl : IsSelectorCode (selectorMask t e) t))).symm
lemma selector_weight_none (e : J → R) : hWitness (selectorMask none e) = 0 := by
  simp [hWitness, wt, selectorMask, indicator2]
lemma selector_weight_some (b : Bool) (e : J → R) : hWitness (selectorMask (some b) e) = 1 := by
  simp only [hWitness, wt, selectorMask, Sum.elim_inl, bool_indicator_eq_one_iff, Option.some.injEq]
  exact Finset.card_eq_one.2 ⟨b, by ext; simp [eq_comm]⟩
lemma weight_selector_mask [Fintype R] [Fintype J] (t : TriState) {e : J → R} (he : e.Injective) :
    wt (selectorMask t e) = hWitness (selectorMask t e) + card J := by
  simp only [wt, hWitness, Finset.card_filter, Fintype.sum_sum_type]
  congr 1
  simp only [selectorMask, Sum.elim_inr, bool_indicator_eq_one_iff, ← Finset.card_filter]
  rw [← Finset.card_univ (α := J), ← Finset.card_image_of_injective _ he]
  congr 1; ext r; simp

def SupportedOnSelector (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma selector_support_indicator_bound [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, DependsOnOneCoord (a · k))
    (hθ : ∀ k, DependsOnOneCoord (θ · k)) : BoundedRepresentation D i ((2 + card R) * w) fun z => indicator2 (SupportedOnSelector (a z) (θ z)) := by
  unfold SupportedOnSelector
  exact BoundedRepresentation.of_indicator (of_size_le (indicator_forall fun q => atom_relation (ha q.1) (hθ q) (ha q.1) fun u v _ => u = 0 ∨ q.1.isLeft → v = 0)
    (by simp [Fintype.card_sum, Fintype.card_prod]))

def restrictSelectorSlots (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma sum_supported_selector_assignments [Fintype R] [Fintype J] (t : TriState) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → LaurentPoly) :
    ∑ θ, indicator2 (SupportedOnSelector (selectorMask t e) θ) * H (restrictSelectorSlots e θ) = ∑ z, H z := by
  rw [← sum_indicator_injective_extend (0 : F) (Prod.map (Sum.inr ∘ e) id : J × Fin w → (Bool ⊕ R) × Fin w)
    (by
      rintro ⟨a, k⟩ ⟨a', k'⟩ h
      simp only [Prod.map, Function.comp, id, Prod.mk.injEq, Sum.inr.injEq] at h
      rw [he h.1, h.2]) H]
  refine Finset.sum_congr rfl fun θ _ => congrArg (· * H (restrictSelectorSlots e θ)) (bool_indicator_congr (forall_congr' fun ⟨q, k⟩ => ?_))
  refine imp_congr_left ?_
  rcases q with c | r <;> simp [selectorMask, bool_indicator_eq_zero_iff]

def sumMatchingMasks [Fintype M] (combinedMask : M → K → F) (a : K → F) (B : M → LaurentPoly) : LaurentPoly := ∑ m, indicator2 (a = combinedMask m) * B m

section
variable [Fintype M] {combinedMask : M → K → F} {a : K → F} {B : M → LaurentPoly}
lemma representative_or_zero_at_mask (h : combinedMask.Injective) (m : M) : sumMatchingMasks combinedMask (combinedMask m) B = B m := by
  simp only [sumMatchingMasks, h.eq_iff, sum_indicator_eq_mul]
lemma mem_range_of_representative_ne_zero (h : sumMatchingMasks combinedMask a B ≠ 0) : ∃ m, a = combinedMask m := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, of_indicator_ne_zero (left_ne_zero_of_mul hm)⟩
lemma representative_or_zero_bound [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → LaurentPoly} (ha : ∀ k, DependsOnOneCoord (a · k))
    (h : ∀ m, BoundedRepresentation D i s (B · m)) :
    BoundedRepresentation D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => sumMatchingMasks combinedMask (a z) (B z) := by
  refine BoundedRepresentation.append2 fun m => BoundedRepresentation.mul (s := card K) ?_ (h m)
  refine BoundedRepresentation.of_indicator (p := fun z => a z = combinedMask m) (congr_fun2 (of_size_le (indicator_forall fun k =>
    atom_relation (ha k) (ha k) (ha k) fun u _ _ => u = combinedMask m k) (by simp)) fun z => bool_indicator_congr funext_iff)
lemma sum_eq_sum_over_masks [Fintype K] (h : combinedMask.Injective) {f : (K → F) → LaurentPoly} (hf : ∀ a, f a ≠ 0 → ∃ m, a = combinedMask m) :
    ∑ a, f a = ∑ m, f (combinedMask m) := by
  refine (Fintype.sum_of_injective combinedMask h _ f (fun a ha => ?_) fun _ => rfl).symm
  by_contra hNonzero
  obtain ⟨m, rfl⟩ := hf a hNonzero
  exact ha ⟨m, rfl⟩
end

lemma sum_selector_indicators_eq_elim {n : ℕ} (t : TriState) (f : Fin n → LaurentPoly) (g : Bool → LaurentPoly) :
    ∑ c, indicator2 (none = t) * f c + ∑ b, indicator2 (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma cut_weight_sum_assignments [Fintype A] {T : (A → F) → (Λ → F) → LaurentPoly} (h : ∀ u, CutOutInWeight2 sd b (T u)) :
    CutOutInWeight2 sd (b + card A) fun x => ∑ u, T u x := by
  exact CutOutInWeight2.pairing_radical_bound (by simp) h
lemma cut_weight_one_side (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → LaurentPoly) :
    CutOutInWeight2 sd 0 fun x => T fun a => x (r a) := by
  exact CutOutInWeight2.cutOutInWeight_zero_of_depends_on_side p fun x y hxy => congrArg T (funext fun a => hxy _ (hr a))
lemma cut_weight_two_inputs_one_side {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → LaurentPoly) : CutOutInWeight2 sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) := by
  exact CutOutInWeight2.cutOutInWeight_zero_of_depends_on_side p fun x y hxy => congrArg₂ T (funext fun a => hxy _ (hr a)) (funext fun a => hxy _ (hr' a))
lemma cut_weight_three_inputs_one_side {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (hSideDoublePrime : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → LaurentPoly) :
    CutOutInWeight2 sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) := by
  refine CutOutInWeight2.cutOutInWeight_zero_of_depends_on_side p fun x y hxy => ?_
  have e : ∀ {B : Type} (q : B → Λ), (∀ a, sd (q a) = p) → (fun a => x (q a)) = fun a => y (q a) :=
    fun q hq => funext fun a => hxy _ (hq a)
  rw [e r hr, e r' hr', e r'' hSideDoublePrime]
lemma cut_weight_substitute_one_side [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → LaurentPoly}
    (h : ∀ u, CutOutInWeight2 sd 0 (T u)) : CutOutInWeight2 sd (card A) fun x => T (fun a => x (r a)) x := by
  refine ((cut_weight_sum_assignments fun u => (cut_weight_one_side r p hr fun v => indicator2 (u = v)).mul (h u)).mono (by simp)).congr fun x => ?_
  exact (sum_indicator_eq_mul_right _ fun u => T u x).symm
end

end
end AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
