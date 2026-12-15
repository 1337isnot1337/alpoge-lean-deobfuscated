/- Reading edition
Defines injectivity for partial maps and proves how transported values behave under
composition, restriction to one summand and translations determined by the output.
-/

module

public import P.Auxiliary.S.SparseSupportRoutingCompression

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

variable {O P Q G J J' : Type}

abbrev modularAction [Fintype O] (φ : O → Option P) (v : O → F) (p : P) : F := maskedPushforward (fun _ => 1) φ v (some p)

def IsPartialInjection (φ : O → Option P) : Prop := ∀ a b p, φ a = some p → φ b = some p → a = b

section
variable [Fintype O] {φ : O → Option P} {v : O → F} {p : P}

lemma action_eq_sum (φ : O → Option P) (v : O → F) (p : P) : modularAction φ v p = ∑ o, indicator2 (φ o = some p) * v o := by
  simp [modularAction, maskedPushforward]

lemma action_eq_of_partial_injection (h : IsPartialInjection φ) {o : O} (e : φ o = some p) : modularAction φ v p = v o := by
  rw [action_eq_sum, Fintype.sum_eq_single o fun o' n => by rw [boolIndicator_of_false fun e' => n (h _ _ _ e' e), zero_mul]]
  simp [e]

lemma action_eq_zero_of_no_preimage (e : ∀ o, φ o ≠ some p) : modularAction φ v p = 0 := by
  rw [action_eq_sum]; exact sum_eq_zero fun o _ => by rw [boolIndicator_of_false (e o), zero_mul]

lemma exists_preimage_of_action_eq_one (e : modularAction φ v p = 1) : ∃ o, φ o = some p := by
  by_contra h
  rw [action_eq_zero_of_no_preimage fun o e => h ⟨o, e⟩] at e
  exact zero_ne_one e

lemma action_congr_fiber {φ' : O → Option Q} {q : Q} (e : ∀ o, φ o = some p ↔ φ' o = some q) : modularAction φ v p = modularAction φ' v q := by
  simp only [action_eq_sum, e]

lemma action_comp [Fintype P] (φ : O → Option P) (ψ : P → Option Q) (v : O → F) (q : Q) :
    modularAction ψ (modularAction φ v) q = modularAction (fun o => (φ o).bind ψ) v q := by
  simp only [action_eq_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  cases h : φ o with
  | none => simp
  | some p => simp [indicator_eq_one_eq_self]
end

def exists_int_lift_of_reduction (Ψ : O → Option (G × (J ⊕ P))) (o : O) : Option (G × J) :=
  (Ψ o).bind fun p => p.2.elim (fun s => some (p.1, s)) fun _ => none

lemma restrict_left_eq_some_iff {Ψ : O → Option (G × (J ⊕ P))} {o : O} {p : G × J} : exists_int_lift_of_reduction Ψ o = some p ↔ Ψ o = some (p.1, .inl p.2) := by
  unfold exists_int_lift_of_reduction
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma IsPartialInjection.exists_int_lift_of_reduction {Ψ : O → Option (G × (J ⊕ P))} (h : IsPartialInjection Ψ) : IsPartialInjection (exists_int_lift_of_reduction Ψ) := fun a b p e e' =>
  h a b _ (restrict_left_eq_some_iff.1 e) (restrict_left_eq_some_iff.1 e')

def composeLeft (Ψ : O → Option (G × (J ⊕ P))) (auxMap : G × J → Option (G × Q)) (o : O) : Option (G × (Q ⊕ P)) :=
  (Ψ o).bind fun p => p.2.elim (fun s => (auxMap (p.1, s)).map (Prod.map id .inl)) fun j => some (p.1, .inr j)

section
variable {Ψ : O → Option (G × (J ⊕ P))} {auxMap : G × J → Option (G × Q)} {o : O} {g : G}

lemma compose_left_inl_iff {q : Q} : composeLeft Ψ auxMap o = some (g, .inl q) ↔ (exists_int_lift_of_reduction Ψ o).bind auxMap = some (g, q) := by
  unfold composeLeft exists_int_lift_of_reduction
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma compose_left_inr_iff {j : P} : composeLeft Ψ auxMap o = some (g, .inr j) ↔ Ψ o = some (g, .inr j) := by
  unfold composeLeft
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma IsPartialInjection.composeLeft (h : IsPartialInjection Ψ) (h' : IsPartialInjection auxMap) : IsPartialInjection (composeLeft Ψ auxMap) := by
  rintro a b ⟨g, q | j⟩ e e'
  · obtain ⟨p, e1, e2⟩ := Option.bind_eq_some_iff.1 (compose_left_inl_iff.1 e)
    obtain ⟨p', e3, hEstimate12⟩ := Option.bind_eq_some_iff.1 (compose_left_inl_iff.1 e')
    obtain rfl := h' _ _ _ e2 hEstimate12
    exact h.exists_int_lift_of_reduction _ _ _ e1 e3
  · exact h _ _ _ (compose_left_inr_iff.1 e) (compose_left_inr_iff.1 e')

lemma compose_left_ne_none (h : Ψ o ≠ none) (h' : ∀ p, exists_int_lift_of_reduction Ψ o = some p → auxMap p ≠ none) : composeLeft Ψ auxMap o ≠ none := by
  unfold composeLeft
  rcases e : Ψ o with _ | ⟨g, s | s⟩
  · exact absurd e h
  · simpa using h' (g, s) (restrict_left_eq_some_iff.2 e)
  · simp

variable [Fintype O] [Fintype G] [Fintype J] (v : O → F)
lemma action_compose_left_inl (q : Q) : modularAction (composeLeft Ψ auxMap) v (g, .inl q) = modularAction auxMap (modularAction (exists_int_lift_of_reduction Ψ) v) (g, q) := by
  rw [action_comp]; exact action_congr_fiber fun _ => compose_left_inl_iff
lemma action_compose_left_inr (j : P) : modularAction (composeLeft Ψ auxMap) v (g, .inr j) = modularAction Ψ v (g, .inr j) := action_congr_fiber fun _ => compose_left_inr_iff
lemma action_restrict_left (p : G × J) : modularAction (exists_int_lift_of_reduction Ψ) v p = modularAction Ψ v (p.1, .inl p.2) := action_congr_fiber fun _ => restrict_left_eq_some_iff
end

def shiftPlacement {T : ℕ} (d : P → BinaryVector T) (φ : BinaryVector T → J → Option P) (o : BinaryVector T × J) : Option (BinaryVector T × P) :=
  (φ o.1 o.2).map fun p => (o.1 + d p, p)

section
variable {T : ℕ} {d : P → BinaryVector T} {φ : BinaryVector T → J → Option P}
lemma shift_placement_eq_some_iff {o : BinaryVector T × J} {p : BinaryVector T × P} : shiftPlacement d φ o = some p ↔ φ o.1 o.2 = some p.2 ∧ o.1 + d p.2 = p.1 := by
  unfold shiftPlacement
  cases φ o.1 o.2 with
  | none => simp
  | some s => simp only [Option.map_some, Option.some.injEq, Prod.ext_iff]; grind

lemma IsPartialInjection.shiftPlacement (h : ∀ g, IsPartialInjection (φ g)) : IsPartialInjection (shiftPlacement d φ) := by
  rintro ⟨g, a⟩ ⟨g', b⟩ p e e'
  obtain ⟨e1, e2⟩ := shift_placement_eq_some_iff.1 e
  obtain ⟨e3, hEstimate12⟩ := shift_placement_eq_some_iff.1 e'
  obtain rfl : g = g' := add_right_cancel (e2.trans hEstimate12.symm)
  exact congrArg _ (h g a b _ e1 e3)

lemma action_shift_placement [Fintype J] (v : BinaryVector T × J → F) (g : BinaryVector T) (p : P) :
    modularAction (shiftPlacement d φ) v (g + d p, p) = modularAction (φ g) (fun a => v (g, a)) p := by
  simp only [action_eq_sum, shift_placement_eq_some_iff, Fintype.sum_prod_type, add_left_inj]
  rw [Fintype.sum_eq_single g fun g' n => by simp [n]]
  simp
end

end
end AuxiliaryTheory.SignedSumProduct.IndexSet
