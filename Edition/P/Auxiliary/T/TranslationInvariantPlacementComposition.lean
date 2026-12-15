/- Reading edition
Defines local and translation invariant size bounds for placement constraints and proves
that shifting and composing placements preserve explicit complexity bounds.
-/

module

public import P.Auxiliary.P.PartialInjectionTransport

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.IndexSet
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {J J' P Q C Kv ι : Type} {s s' T : ℕ}

lemma hasTranslationInvariantSize_of_unique_extension {B : Type} [Fintype B] {p : (BinaryVector T → ι ⊕ B → F) → Prop} {q : (BinaryVector T → ι → F) → Prop}
    (h : hasTranslationInvariantSize s fun x => indicator2 (p x)) (f : (BinaryVector T → ι → F) → BinaryVector T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : hasTranslationInvariantSize (card B + s) fun x => indicator2 (q x) :=
  translated_mono_congr (translated_sum_aux h) le_rfl fun x => (Carry2.sum_indicator_eq_mul _ (e x)).symm

lemma hasTranslationInvariantSize_and {p q : (BinaryVector T → ι → F) → Prop} (h : hasTranslationInvariantSize s fun x => indicator2 (p x)) (h' : hasTranslationInvariantSize s' fun x => indicator2 (q x)) :
    hasTranslationInvariantSize (s + s') fun x => indicator2 (p x ∧ q x) := translated_mono_congr (translated_mul h h') le_rfl fun _ => bool_indicator_and _ _

lemma hasTranslationInvariantSize_forall {I : Type} [Fintype I] {p : I → (BinaryVector T → ι → F) → Prop} (h : ∀ i, hasTranslationInvariantSize s fun x => indicator2 (p i x)) :
    hasTranslationInvariantSize (card I * s) fun x => indicator2 (∀ i, p i x) := by
  have key : ∀ S : Finset I, hasTranslationInvariantSize (#S * s) fun x => indicator2 (∀ i ∈ S, p i x) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact translated_mono_congr (local_rules.loc (representable_one (s := 0))) (by simp) fun x => by simp
    | insert i S hi ih => exact translated_mono_congr (hasTranslationInvariantSize_and (h i) ih) (by simp [hi, add_mul, add_comm]) fun x => by simp
  simpa using key univ

variable [Fintype J] [Fintype J']

def HasPlacementSize (Kv : Type) (s : ℕ) (Good : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  hasSizeBound s fun x : (J ⊕ P) × (C ⊕ Kv) → F => indicator2 (Good (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = routedValue2 (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def HasInvariantPlacementSize (Kv : Type) (s : ℕ) (Good : (BinaryVector T × J → C → F) → Prop)
    (Ψ : (BinaryVector T × J → C → F) → BinaryVector T × J → Option (BinaryVector T × P)) : Prop :=
  hasTranslationInvariantSize s fun x : BinaryVector T → (J ⊕ P) × (C ⊕ Kv) → F => indicator2 (Good (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = routedValue2 (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma HasInvariantPlacementSize.mono {Good : (BinaryVector T × J → C → F) → Prop} {Ψ : (BinaryVector T × J → C → F) → BinaryVector T × J → Option (BinaryVector T × P)}
    (h : HasInvariantPlacementSize Kv s Good Ψ) (hs : s ≤ s') : HasInvariantPlacementSize Kv s' Good Ψ := local_rules.mono h hs

lemma HasPlacementSize.shiftPlacement {Good : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : HasPlacementSize Kv s Good φ) (d : P → BinaryVector T) :
    HasInvariantPlacementSize Kv s (fun c => ∀ g, Good fun a => c (g, a)) fun c => shiftPlacement d fun g => φ fun a => c (g, a) := by
  refine translated_mono_congr (translated_product_of_local (reindex_vars h fun y => (y.1.elim 0 d, y))) le_rfl fun x => ?_
  simp only [prod_boolIndicator, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, forall_and]
  refine bool_indicator_congr (and_congr_right' ⟨fun H g p r => by rw [H, action_shift_placement], fun H g p r => ?_⟩)
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + d p := ⟨g - d p, by simp⟩
  rw [H, action_shift_placement]

def leftOutputKeys {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  routedValue2 (exists_int_lift_of_reduction Ψ) (c · t) o

lemma HasInvariantPlacementSize.composeLeft [Fintype C] [Fintype Kv] {Good : (BinaryVector T × J → C → F) → Prop} {OtherGrowthFunction : (BinaryVector T × J' → C → F) → Prop}
    {Ψ : (BinaryVector T × J → C → F) → BinaryVector T × J → Option (BinaryVector T × (J' ⊕ P))}
    {leftMap : (BinaryVector T × J' → C → F) → BinaryVector T × J' → Option (BinaryVector T × Q)} (h : HasInvariantPlacementSize Kv s Good Ψ) (h' : HasInvariantPlacementSize Kv s' OtherGrowthFunction leftMap) :
    HasInvariantPlacementSize Kv (card J' * (card C + card Kv) + (s + s')) (fun c => Good c ∧ OtherGrowthFunction (leftOutputKeys (Ψ c) c))
      fun c => composeLeft (Ψ c) (leftMap (leftOutputKeys (Ψ c) c)) := by
  have h1 := translated_comp_coordwise (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J ⊕ J' ⊕ P) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inl (.inl a, i.2)) (Sum.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inr p), i.2))))
    h fun _ => DependsOnOneCoord.coord3 _
  have h2 := translated_comp_coordwise (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J' ⊕ Q) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inl p), i.2))) h' fun _ => DependsOnOneCoord.coord3 _
  refine translated_mono_congr (hasTranslationInvariantSize_of_unique_extension (hasTranslationInvariantSize_and h1 h2) (fun x g i => routedValue2 (exists_int_lift_of_reduction (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
    (fun o => x o.1 (.inl o.2, i.2)) (g, i.1)) fun x b => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := J'), Sum.forall (α := Q), action_compose_left_inl, action_compose_left_inr]
  constructor
  · rintro ⟨⟨g1, e1⟩, g2, e2⟩
    obtain rfl : b = fun g i => routedValue2 (exists_int_lift_of_reduction (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
        (fun o => x o.1 (.inl o.2, i.2)) (g, i.1) :=
      funext₂ fun g i => ((e1 g).1 i.1 i.2).trans (action_restrict_left _ (g, i.1)).symm
    exact ⟨rfl, ⟨g1, g2⟩, fun g => ⟨e2 g, (e1 g).2⟩⟩
  · rintro ⟨rfl, ⟨g1, g2⟩, e⟩
    exact ⟨⟨g1, fun g => ⟨fun _ _ => action_restrict_left .., (e g).2⟩⟩, g2, fun g => (e g).1⟩

end
end AuxiliaryTheory.SignedSumProduct.IndexSet
