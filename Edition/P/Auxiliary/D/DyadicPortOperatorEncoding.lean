/- Reading edition
Chooses shifted-base encodings of bounded operators, encodes ports via operator codes and
argument labels, and shows the product of selected shifted bases equals the saturated sum
of operator products.
-/

module

public import P.Auxiliary.D.DyadicBlockProductBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ShiftedNames
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a n codeLength : ℕ} {𝓜 : BaseFamily l} (e : ∀ k, 𝓜.RelationInput k ↪ Fin (a + 1)) (cd : 𝓜.squareCoords → Fin codeLength → F)

lemma selected_shifted_base_zero_eq_one {cd : 𝓜.squareCoords → Fin codeLength → F} (h0 : ∀ k, cd k ≠ 0) (sh : Fin (a + 1) × Fin l → F)
    (u : Fin (a + 1) → LatticeExpression l) : selectedShiftedBase e cd 0 sh u = 1 :=
  prod_eq_one fun k _ => ite_eq_right (h0 k).symm

lemma exists_shifted_base_encoding (Λ : Type) (f : (Λ → LatticeExpression l) → LaurentPoly) :
    ∃ (baseSelection : Fin codeLength → F) (sh : Fin (a + 1) × Fin l → F) (hAnalytic2 : Fin (a + 1) → Option Λ),
      cd.Injective → 𝓜.FieldInequalityAt Λ f → ∀ w, f w = selectedShiftedBase e cd baseSelection sh fun r => (hAnalytic2 r).elim 0 w := by
  by_cases hf : 𝓜.FieldInequalityAt Λ f
  · obtain ⟨k, arg, s, hs⟩ := hf
    exact ⟨cd k, fun q => Function.extend (e k) s 0 q.1 q.2, Function.extend (e k) arg default,
      fun hc _ w => by simp [hs, selectedShiftedBase, hc.eq_iff, (e k).injective.extend_apply]⟩
  · exact ⟨0, 0, default, fun _ h => absurd h hf⟩

def operatorBaseCode {Λ : Type} (f : (Λ → LatticeExpression l) → LaurentPoly) : Fin codeLength → F := (exists_shifted_base_encoding e cd Λ f).choose
def operatorShift {Λ : Type} (f : (Λ → LatticeExpression l) → LaurentPoly) : Fin (a + 1) × Fin l → F := (exists_shifted_base_encoding e cd Λ
    f).choose_spec.choose
def operatorArgument {Λ : Type} (f : (Λ → LatticeExpression l) → LaurentPoly) : Fin (a + 1) → Option Λ :=
  (exists_shifted_base_encoding e cd Λ f).choose_spec.choose_spec.choose
lemma operator_eq_selected_shifted_base {Λ : Type} {f : (Λ → LatticeExpression l) → LaurentPoly} (hc : cd.Injective) (h : 𝓜.FieldInequalityAt Λ f) (w : Λ → LatticeExpression
    l) :
    f w = selectedShiftedBase e cd (operatorBaseCode e cd f) (operatorShift e cd f) fun r => (operatorArgument e cd f r).elim 0 w :=
  (exists_shifted_base_encoding e cd Λ f).choose_spec.choose_spec.choose_spec hc h w

variable {Λ C T : Type} (st : Λ → Option (Option T)) (op : C → (Λ → LatticeExpression l) → LaurentPoly)

def portOutput : C ⊕ Λ → Option T := Sum.elim (fun _ => none) fun i => (st i).join
def act2 (b : Bool) (j : C ⊕ Λ) : Prop := cond b (portOutput st j ≠ none) (j.elim (op · ≠ 1) (st · ≠ none))
def activeArgument (j : C ⊕ Λ) (r : Fin (a + 1)) : Option Λ :=
  j.elim (fun c => if (operatorArgument e cd (op c) r).map st = some none then none else operatorArgument e cd (op c) r) some
def portEncoding (cn : Option Λ ↪ (Fin n → F)) (j : C ⊕ Λ) : ShiftedBaseIndex codeLength l (a + 1) n → F :=
  Sum.elim (j.elim (fun c => operatorBaseCode e cd (op c)) 0) (Sum.elim (j.elim (fun c => operatorShift e cd (op c)) 0)
    fun p => cn (activeArgument e cd st op j p.1) p.2)

lemma active_argument_ne_absent {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : act2 st op b j) (r : Fin (a
    + 1)) :
    activeArgument e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [activeArgument, Sum.elim_inl]; split_ifs with h <;> aesop
  · rintro ⟨⟩; cases b <;> simp [act2, portOutput, hi] at hj

lemma decode_operator_port {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.FieldInequalityAt Λ (op c)) {w : Λ
    → LatticeExpression l}
    (hw : ∀ i, st i = none → w i = 0) :
    selectedShiftedBase e cd (fun k => portEncoding e cd st op cn (.inl c) (.inl k)) (fun k => portEncoding e cd st op cn (.inl c)
      (.inr (.inl k)))
      (fun r => (activeArgument e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [operator_eq_selected_shifted_base e cd hc h w]; congr 1; funext r; simp only [activeArgument, Sum.elim_inl]; split_ifs <;> aesop

variable {StateSequenceIndex OperatorSequenceIndex : Type} [Fintype StateSequenceIndex] [Fintype OperatorSequenceIndex] (stateNames : StateSequenceIndex → Option (C ⊕ Λ)) (operatorNames : OperatorSequenceIndex → Option (C ⊕
    Λ))

def routedArgument : StateSequenceIndex × Fin (a + 1) ⊕ OperatorSequenceIndex → Option Λ :=
  Sum.elim (fun j => (stateNames j.1).bind (activeArgument e cd st op · j.2)) fun s => (operatorNames s).bind (activeArgument e cd st op · 0)

lemma unused_argument_iff_absent (hi : ∀ j, act2 st op false j ↔ ∃ s, stateNames s = some j) (ho : ∀ j, act2 st op true j ↔ ∃ s,
    operatorNames s = some j)
    (i : Λ) : (∀ j, routedArgument e cd st op stateNames operatorNames j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨s, hs'⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [routedArgument, hs', activeArgument])
  · rintro (⟨s, r⟩ | s) hj <;> obtain ⟨j, h1, h2⟩ := Option.bind_eq_some_iff.1 hj
    exacts [active_argument_ne_absent e cd st op hs ((hi j).2 ⟨s, h1⟩) r h2, active_argument_ne_absent e cd st op hs ((ho j).2
      ⟨s, h1⟩) 0 h2]

lemma prod_decoded_inputs_eq_prod_operators [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k,
    cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.FieldInequalityAt Λ (op c)) (hi : ∀ j, act2 st op false j ↔ ∃ s, stateNames s = some j)
    (hu : ∀ s s' j, stateNames s = some j → stateNames s' = some j → s = s') {w : Λ → LatticeExpression l} (hw : ∀ i, st i = none →
      w i = 0) :
    ∏ s, selectedShiftedBase e cd (fun k => (stateNames s).elim 0 (portEncoding e cd st op cn) (.inl k))
      (fun k => (stateNames s).elim 0 (portEncoding e cd st op cn) (.inr (.inl k)))
      (fun r => (routedArgument e cd st op stateNames operatorNames (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  trans ∏ s, (stateNames s).elim 1 (Sum.elim (op · w) 1)
  · refine prod_congr rfl fun s _ => ?_
    rcases hs : stateNames s with _ | c | i <;> try exact selected_shifted_base_zero_eq_one e h0 _ _
    simp only [routedArgument, Sum.elim_inl, hs]
    exact decode_operator_port e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
  rw [← prod_filter_ne_one]
  refine (prod_image (f := fun o : Option (C ⊕ Λ) => o.elim 1 (Sum.elim (op · w) 1))
    fun s hs s' _ h' => ?_).symm.trans ((prod_subset (subset_univ _) fun o _ ho => ?_).trans
    (by simp))
  · rcases hj : stateNames s with _ | j; · simp [hj] at hs
    exact hu s s' j hj (h' ▸ hj)
  · rcases o with _ | c | i <;> try rfl
    by_contra hNonzero
    obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun h1 => hNonzero (by simp [h1])
    exact ho (mem_image.2 ⟨s, by simpa [hs] using hNonzero, hs⟩)

lemma saturated_iff_zero_and_outputs (ho : ∀ j, act2 st op true j ↔ ∃ s, operatorNames s = some j) (x : T → LatticeExpression l) (w : Λ → LatticeExpression l) :
    (∀ i, IsSaturated2 x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((operatorNames s).bind (portOutput st)).elim 0 x = (routedArgument e cd st op stateNames operatorNames (.inr s)).elim 0 w := by
  constructor
  · refine fun H => ⟨fun i hi => by simpa [hi, IsSaturated2] using H i, fun s => ?_⟩
    rcases hs : operatorNames s with _ | _ | i
    · simp [routedArgument, hs]
    · simpa [act2, portOutput] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩; have h2 := H i
      rcases hst : st i with _ | _ | t <;> simp_all [act2, portOutput, routedArgument, activeArgument, IsSaturated2]
  · rintro ⟨h1, h2⟩ i; rcases hst : st i with _ | _ | t
    iterate 2 simp_all [IsSaturated2]
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [act2, portOutput, hst])
      simpa [routedArgument, hs, portOutput, activeArgument, hst, IsSaturated2, eq_comm] using h2 s

lemma consistent_block_sum_eq_saturated_sum [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hNoneZero : cn none = 0) (hc :
    cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.FieldInequalityAt Λ (op c))
    (hi : ∀ j, act2 st op false j ↔ ∃ s, stateNames s = some j) (ho : ∀ j, act2 st op true j ↔ ∃ s, operatorNames s =
      some j)
    (hu : ∀ s s' j, stateNames s = some j → stateNames s' = some j → s = s') (x : T → LatticeExpression l) :
    consistentBlockSum e cd (fun s => (stateNames s).elim 0 (portEncoding e cd st op cn))
      (fun s k => (operatorNames s).elim 0 (portEncoding e cd st op cn) (.inr (.inr (0, k)))) (fun s => ((operatorNames s).bind
        (portOutput st)).elim 0 x) =
      ∑ w, indicator2 (∀ i, IsSaturated2 x (st i) (w i)) * ∏ c, op c w := by
  have hS := saturated_iff_zero_and_outputs e cd st op stateNames operatorNames ho x
  simp only [consistentBlockSum, indicator2, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine (congrArg (Finset.sum · _) (?_ : _ = image (fun w J => (routedArgument e cd st op stateNames operatorNames (.inl J)).elim
    0 w)
    (filter (fun w => ∀ i, IsSaturated2 x (st i) (w i)) univ))).trans ((sum_image fun w hw w' hw' h =>
    funext fun i => ?_).trans (sum_congr rfl fun w hw =>
    prod_decoded_inputs_eq_prod_operators e cd st op stateNames operatorNames hc h0 h hi hu ((hS w).1 (mem_filter.1 hw).2).1))
  · ext u; simp only [mem_filter, mem_univ, true_and, mem_image]
    refine (Iff.of_eq (congrArg (ConsistentWithZero · _) (funext₂ fun J k => ?_))).trans
      ((consistent_iff_exists_assignment hNoneZero (routedArgument e cd st op stateNames operatorNames) _).trans ?_)
    · rcases J with ⟨s, r⟩ | s <;> simp only [routedArgument, Sum.elim_inl, Sum.elim_inr] <;>
        [cases stateNames s; cases operatorNames s] <;> simp [portEncoding, hNoneZero]
    simp only [unused_argument_iff_absent e cd st op stateNames operatorNames hi ho]
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, hS, funext_iff, eq_comm, and_assoc, and_comm,
      and_left_comm]
  by_cases hs : st i = none
  · rw [((hS w).1 (by simpa using hw)).1 i hs, ((hS w').1 (by simpa using hw')).1 i hs]
  · obtain ⟨s, hs'⟩ := (hi (.inr i)).1 hs
    simpa [routedArgument, hs', activeArgument] using congrFun h (s, 0)

end
end AuxiliaryTheory.SignedSumProduct.ShiftedNames
