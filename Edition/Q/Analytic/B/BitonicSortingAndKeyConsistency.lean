/- Reading edition
Constructs a bitonic sorting network followed by key checks and proves that at most (u +
1)² layers suffice to detect unequal entries sharing a monotone key.
-/

module
public import Q.Analytic.C.ComparatorLayersAndKeyConsistency
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace TensorRestrictions.sortedRowsIndicator
open FiniteConstructions
set_option linter.unusedSectionVars false

abbrev LayerList (u : ℕ) := List (BinaryVector u × Fin u)
def degreeBlock {u} (b : ZMod 2) (p : BinaryVector u) : BinaryVector (u + 1) := Fin.cons b p
def lift {u} (L : LayerList u) : LayerList (u + 1) := L.map fun l => (degreeBlock 0 l.1, l.2.succ)
def extend5 : ∀ u, LayerList u
  | 0 => []
  | u + 1 => (degreeBlock 1 0, 0) :: lift (extend5 u)
def exists_binary_sort_permutation : ∀ u, LayerList u
  | 0 => []
  | u + 1 => lift (exists_binary_sort_permutation u) ++ (degreeBlock 1 1, 0) :: lift (extend5 u)
def keyCheckLayers : ∀ u, LayerList u
  | 0 => []
  | u + 1 => (degreeBlock 1 1, 0) :: lift (keyCheckLayers u)
def val : ∀ {u}, BinaryVector u → ℕ
  | 0, _ => 0
  | u + 1, p => (p 0).val * 2 ^ u + val (Fin.tail p)

variable {u : ℕ} {α β : Type} [LinearOrder α] [LinearOrder β] {key : α → β}

private lemma zmod_two_eq_zero_or_one : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

lemma cons_add_cons (a b) (p q : BinaryVector u) : degreeBlock a p + degreeBlock b q = degreeBlock (a + b) (p + q) := by
  funext i; induction i using Fin.cases <;> simp [degreeBlock]
lemma binary_cons_cases {P : BinaryVector (u + 1) → Prop} (h0 : ∀ p, P (degreeBlock 0 p)) (h1 : ∀ p, P (degreeBlock 1 p)) (p) : P p := by
  rw [← Fin.cons_self_tail p]
  rcases zmod_two_eq_zero_or_one (p 0) with h | h <;> rw [h]
  exacts [h0 _, h1 _]
lemma val_cons_zero (p : BinaryVector u) : val (degreeBlock 0 p) = val p := by
  simp [val, degreeBlock]
lemma val_cons_one (p : BinaryVector u) : val (degreeBlock 1 p) = 2 ^ u + val p := by
  simp [val, degreeBlock, show (1 : ZMod 2).val = 1 from rfl]
lemma zmod_two_one_add_one : (1 + 1 : ZMod 2) = 0 := by
  decide
lemma val_succ_add_val (p : BinaryVector u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => simp [val]
  | succ u ih =>
    rw [show (1 : BinaryVector (u + 1)) = degreeBlock 1 1 from (Fin.cons_self_tail 1).symm]
    induction p using binary_cons_cases with
    | h0 p => rw [cons_add_cons, zero_add, val_cons_zero, val_cons_one, pow_succ]; have := ih p; omega
    | h1 p => rw [cons_add_cons, zmod_two_one_add_one, val_cons_zero, val_cons_one, pow_succ]; have := ih p; omega
lemma val_zero2 : val (0 : BinaryVector u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => rw [show (0 : BinaryVector (u + 1)) = degreeBlock 0 0 from (Fin.cons_self_tail 0).symm, val_cons_zero, ih]

noncomputable def applyLayers : LayerList u → (BinaryVector u → α) → BinaryVector u → α
  | [], it => it
  | l :: L, it => applyLayers L (compareLayer l it)
lemma run_append (L L' : LayerList u) (it : BinaryVector u → α) : applyLayers (L ++ L') it = applyLayers L' (applyLayers L it) := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => exact ih _
lemma key_consistent_append_tail (L L' : LayerList u) (it : BinaryVector u → α) (h : SlotIndex2 key (L ++ L') it) :
    SlotIndex2 key L' (applyLayers L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma lift_layer_apply_cons (l : BinaryVector u × Fin u) (it : BinaryVector (u + 1) → α) (b) :
    (fun p => compareLayer (degreeBlock 0 l.1, l.2.succ) it (degreeBlock b p)) = compareLayer l fun p => it (degreeBlock b p) := by
  funext p
  simp only [compareLayer, cons_add_cons, add_zero, show degreeBlock b p l.2.succ = p l.2 from Fin.cons_succ _ _ _]
lemma run_lift_cons (L : LayerList u) (it : BinaryVector (u + 1) → α) (b p) :
    applyLayers (lift L) it (degreeBlock b p) = applyLayers L (fun p => it (degreeBlock b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih =>
    simp only [lift, List.map_cons, applyLayers] at ih ⊢
    rw [ih, lift_layer_apply_cons]
lemma key_consistent_of_lift (L : LayerList u) (it : BinaryVector (u + 1) → α) (b) (h : SlotIndex2 key (lift L) it) :
    SlotIndex2 key L fun p => it (degreeBlock b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    refine And.intro (fun p hp => ?_) (by rw [← lift_layer_apply_cons]; exact ih _ h.2)
    have := h.1 (degreeBlock b p); simp only [cons_add_cons, add_zero] at this; exact this hp
lemma cross_layer_cons_zero (x p : BinaryVector u) (it : BinaryVector (u + 1) → α) :
    compareLayer (degreeBlock 1 x, 0) it (degreeBlock 0 p) = min (it (degreeBlock 0 p)) (it (degreeBlock 1 (p + x))) := by
  have h0 : degreeBlock 0 p 0 = 0 := Fin.cons_zero _ _
  simp only [compareLayer]; rw [h0, if_pos rfl, cons_add_cons, zero_add]
lemma compare_layer_cons_one_eq_max (x p : BinaryVector u) (it : BinaryVector (u + 1) → α) :
    compareLayer (degreeBlock 1 x, 0) it (degreeBlock 1 p) = max (it (degreeBlock 1 p)) (it (degreeBlock 0 (p + x))) := by
  have h0 : degreeBlock 1 p 0 = 1 := Fin.cons_zero _ _
  simp only [compareLayer]; rw [h0, if_neg (by decide), cons_add_cons, zmod_two_one_add_one]

lemma layer_output_eq_input (l) (it : BinaryVector u → α) (p) : ∃ q, compareLayer l it p = it q := by
  unfold compareLayer
  split_ifs
  · rcases min_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
  · rcases max_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
lemma run_output_eq_input (L : LayerList u) (it : BinaryVector u → α) (p) : ∃ q, applyLayers L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, hq⟩ := ih (compareLayer l it)
    obtain ⟨r, hr⟩ := layer_output_eq_input l it q
    exact ⟨r, hq.trans hr⟩
lemma input_eq_run_output (L : LayerList u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : BinaryVector u → α) (p) :
    ∃ q, it p = applyLayers L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    have hl := hL l (by simp)
    have e : p + l.1 + l.1 = p := funext fun i => by simp [add_assoc, CharTwo.add_self_eq_zero]
    obtain ⟨r, hr⟩ : ∃ r, compareLayer l it r = it p := by
      rcases le_total (it p) (it (p + l.1)) with h' | h' <;> rcases zmod_two_eq_zero_or_one (p l.2) with h | h <;>
        [use p; use p + l.1; use p + l.1; use p] <;> simp +decide [compareLayer, h, hl, h', e]
    obtain ⟨q, hq⟩ := ih (fun l' h' => hL l' (by simp [h'])) (compareLayer l it) r
    exact ⟨q, hr.symm.trans hq⟩

def SortedByValue (it : BinaryVector u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def BinaryIndex (it : BinaryVector u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma join2 {L : LayerList u} (ih : ∀ it : BinaryVector u → α, BinaryIndex it → SortedByValue (applyLayers L it)) (it : BinaryVector (u + 1) → α)
    (h0 : BinaryIndex fun p => it (degreeBlock 0 p)) (h1 : BinaryIndex fun p => it (degreeBlock 1 p))
    (h : ∀ t p q, t ≤ it (degreeBlock 0 p) → t ≤ it (degreeBlock 1 q)) : SortedByValue (applyLayers (lift L) it) := by
  intro P Q hPQ
  induction P using binary_cons_cases <;> induction Q using binary_cons_cases <;>
    simp only [run_lift_cons, val_cons_zero, val_cons_one] at hPQ ⊢ <;> rename_i p q
  · exact ih _ h0 p q hPQ
  · obtain ⟨p', hp⟩ := run_output_eq_input L (fun p => it (degreeBlock 0 p)) p
    obtain ⟨q', hq⟩ := run_output_eq_input L (fun p => it (degreeBlock 1 p)) q
    rw [hp, hq]; exact h _ p' q' le_rfl
  · have := val_succ_add_val q; omega
  · exact ih _ h1 p q (by omega)

lemma merge_sorts_bitonic (u) : ∀ it : BinaryVector u → α, BinaryIndex it → SortedByValue (applyLayers (extend5 u) it) := by
  induction u with
  | zero => intro it _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hb
    simp only [extend5, applyLayers]
    refine join2 ih _ ?_ ?_ ?_ <;> simp only [cross_layer_cons_zero, compare_layer_cons_one_eq_max, add_zero]
    rotate_right
    · intro t p q hpq
      rcases hb t with ⟨a, b, hS | hS⟩ <;>
        simp only [le_min_iff, le_max_iff, hS, val_cons_zero, val_cons_one] at hpq ⊢ <;>
        have := val_succ_add_val p <;> have := val_succ_add_val q <;> omega
    all_goals
      intro t
      rcases hb t with ⟨a, b, hS | hS⟩ <;> simp only [le_min_iff, le_max_iff, hS, val_cons_zero, val_cons_one] <;>
        by_cases h1 : 2 ^ u ≤ a <;> by_cases h2 : b ≤ 2 ^ u <;>
        first
        | exact ⟨a, b - 2 ^ u, .inl fun p => by have := val_succ_add_val p; omega⟩
        | exact ⟨a, b - 2 ^ u, .inr fun p => by have := val_succ_add_val p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inl fun p => by have := val_succ_add_val p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inr fun p => by have := val_succ_add_val p; omega⟩
        | exact ⟨a, b, .inl fun p => by have := val_succ_add_val p; omega⟩
        | exact ⟨a, b, .inr fun p => by have := val_succ_add_val p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inl fun p => by have := val_succ_add_val p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inr fun p => by have := val_succ_add_val p; omega⟩

lemma SortedByValue.dyadicThreshold {it : BinaryVector u → α} (h : SortedByValue it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases hex : ∃ n p, val p = n ∧ t ≤ it p
  · refine ⟨Nat.find hex, fun p => ⟨fun hp => Nat.find_min' hex ⟨p, rfl, hp⟩, fun hp => ?_⟩⟩
    obtain ⟨p0, h0, ht⟩ := Nat.find_spec hex
    exact ht.trans (h p0 p (by omega))
  · refine ⟨2 ^ u, fun p => ⟨fun hp => (hex ⟨_, p, rfl, hp⟩).elim, fun hp => ?_⟩⟩
    have := val_succ_add_val p; omega

lemma sorting_network_sorts (u) : ∀ it : BinaryVector u → α, SortedByValue (applyLayers (exists_binary_sort_permutation u) it) := by
  induction u with
  | zero => intro it p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    simp only [exists_binary_sort_permutation, run_append, applyLayers]
    refine join2 (merge_sorts_bitonic u) _ ?_ ?_ ?_ <;> simp only [cross_layer_cons_zero, compare_layer_cons_one_eq_max, run_lift_cons] <;> intro t <;>
      obtain ⟨a, ha⟩ := (ih fun p => it (degreeBlock 0 p)).dyadicThreshold t <;>
      obtain ⟨b, hb⟩ := (ih fun p => it (degreeBlock 1 p)).dyadicThreshold t <;>
      simp only [le_min_iff, le_max_iff, ha, hb]
    · exact ⟨a, 2 ^ u - b, .inl fun p => by have := val_succ_add_val p; omega⟩
    · exact ⟨2 ^ u - a, b, .inr fun p => by have := val_succ_add_val p; omega⟩
    · intro p q hpq
      have := val_succ_add_val p; have := val_succ_add_val q; omega

lemma equal_of_sorted_key_checks (hk : Monotone key) (u) : ∀ it : BinaryVector u → α, SortedByValue it → SlotIndex2 key (keyCheckLayers u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => intro it _ _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hs hp
    simp only [keyCheckLayers, SlotIndex2] at hp
    obtain ⟨h1, hp⟩ := hp
    have hfix : compareLayer (degreeBlock 1 1, 0) it = it := by
      funext P
      induction P using binary_cons_cases with
      | h0 p =>
        rw [cross_layer_cons_zero, min_eq_left (hs _ _ ?_)]; rw [val_cons_zero, val_cons_one]; have := val_succ_add_val p; omega
      | h1 p =>
        rw [compare_layer_cons_one_eq_max, max_eq_left (hs _ _ ?_)]; rw [val_cons_zero, val_cons_one]; have := val_succ_add_val (p + 1); omega
    rw [hfix] at hp
    have hh (b : ZMod 2) := ih (fun p => it (degreeBlock b p))
      (fun p q h => hs _ _ (by simpa [val, degreeBlock] using h)) (key_consistent_of_lift _ _ b hp)
    have cross p q (hk' : key (it (degreeBlock 0 p)) = key (it (degreeBlock 1 q))) : it (degreeBlock 0 p) = it (degreeBlock 1 q) := by
      have h0 := val_succ_add_val (0 : BinaryVector u); have := val_succ_add_val p
      rw [zero_add, val_zero2] at h0
      have hZeroPToZeroOne := hk (hs (degreeBlock 0 p) (degreeBlock 0 1) (by rw [val_cons_zero, val_cons_zero]; omega))
      have hZeroOneToOneZero := hk (hs (degreeBlock 0 1) (degreeBlock 1 0) (by rw [val_cons_zero, val_cons_one]; omega))
      have hOneZeroToOneQ := hk (hs (degreeBlock 1 0) (degreeBlock 1 q) (by rw [val_cons_one, val_cons_one, val_zero2]; omega))
      have hAtZeroOne := h1 (degreeBlock 0 1)
      rw [cons_add_cons, zero_add, show (1 + 1 : BinaryVector u) = 0 from funext fun _ => zmod_two_one_add_one] at hAtZeroOne
      rw [hh 0 p 1 (by order), hAtZeroOne (by order), hh 1 0 q (by order)]
    intro P Q hPQ
    induction P using binary_cons_cases <;> induction Q using binary_cons_cases
    exacts [hh 0 _ _ hPQ, cross _ _ hPQ, (cross _ _ hPQ.symm).symm, hh 1 _ _ hPQ]

private lemma merge_sort_layers_flip_selected_bit (u) : (∀ l ∈ extend5 u, l.1 l.2 = 1) ∧ ∀ l ∈ exists_binary_sort_permutation u, l.1 l.2 = 1 := by
  induction u <;> simp only [extend5, exists_binary_sort_permutation, lift, List.forall_mem_map, List.forall_mem_cons,
    List.forall_mem_append, degreeBlock, Fin.cons_succ, Fin.cons_zero] at * <;> simp_all

theorem exists_grouping_perm_with_size_bound : FiniteConstructions.KeyConsistencyNetwork := by
  have hm : ∀ u, (extend5 u).length = u ∧ (keyCheckLayers u).length = u := fun u => by
    induction u <;> simp_all [extend5, keyCheckLayers, lift]
  have hs : ∀ u, (exists_binary_sort_permutation u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp_all [exists_binary_sort_permutation, lift]; nlinarith
  intro u
  refine ⟨exists_binary_sort_permutation u ++ keyCheckLayers u, by simp [hm]; nlinarith [hs u], ?_⟩
  intro α β _ _ key hk it
  constructor
  · intro hp p q hpq
    have hinj := equal_of_sorted_key_checks hk u _ (sorting_network_sorts u it) (key_consistent_append_tail _ _ _ hp)
    obtain ⟨p', hp'⟩ := input_eq_run_output _ (merge_sort_layers_flip_selected_bit u).2 it p
    obtain ⟨q', hq'⟩ := input_eq_run_output _ (merge_sort_layers_flip_selected_bit u).2 it q
    rw [hp', hq'] at hpq ⊢; exact hinj _ _ hpq
  · intro h
    suffices ∀ (L : LayerList u) (it : BinaryVector u → α), (∀ p q, key (it p) = key (it q) → it p = it q) →
        SlotIndex2 key L it from this _ _ h
    intro L
    induction L with
    | nil => intros; trivial
    | cons l L ih =>
      intro it h
      refine And.intro (fun p => h _ _) (ih _ fun p q => ?_)
      obtain ⟨p', hp⟩ := layer_output_eq_input l it p
      obtain ⟨q', hq⟩ := layer_output_eq_input l it q
      rw [hp, hq]; exact h _ _

end TensorRestrictions.sortedRowsIndicator
