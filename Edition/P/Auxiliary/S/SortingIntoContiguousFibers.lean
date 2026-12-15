/- Reading edition
Defines when a labeling has contiguous fibers in a fixed order and constructs a sorting
permutation whose equality constraint is efficiently representable. Converts keyed
placements into ordinary placements after sorting.
-/

module
public import P.Auxiliary.K.KeyMatchingWithOverflowSlotsPart2
import P.Auxiliary.S.SignMatrixAndSortingCircuits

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

variable {J : Type} [Fintype J] {n : ℕ}

def HasContiguousFibers {R : Type} (e : J ≃ Fin n) (k : J → R) : Prop :=
  ∀ s s' s'', e s ≤ e s' → e s' ≤ e s'' → k s = k s'' → k s' = k s

lemma exists_grouping_perm_with_size_bound {C : Type} [Fintype C] [Nonempty C] (e : J ≃ Fin (n + 1)) {T : ℕ} (hn : n + 1 ≤ 2 ^ T)
    (hC : card C ≤ T + 1) : ∃ σ : (J → C → F) → J ≃ J, (∀ c : J → C → F, HasContiguousFibers e fun s => c (σ c s)) ∧
      hasSizeBound (10 ^ 5 * (n + 1) * (T + 1) ^ 3) fun x : Bool × J × C → F =>
        indicator2 (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t)) := by
  classical
  let enumC : Fin (card C) → C := (Fintype.equivFin C).symm
  let key : (J → C → F) → Fin (n + 1) → ℕ := fun c q => binaryEncode fun i => c (e.symm q) (enumC i)
  refine ⟨fun c => (e.trans (Tuple.sort (key c))).trans e.symm, fun c => ?_, ?_⟩
  · intro s s' s'' h1 h2 h3
    simp only [Equiv.trans_apply] at h3 ⊢
    have hm := Tuple.monotone_sort (key c)
    have a1 := hm h1
    have a2 := hm h2
    simp only [Function.comp_apply] at a1 a2
    have a3 : key c (Tuple.sort (key c) (e s)) = key c (Tuple.sort (key c) (e s'')) := by
      simp only [key, h3]
    have hSortedKeyEq : key c (Tuple.sort (key c) (e s')) = key c (Tuple.sort (key c) (e s)) := by
      have hSortedKeyLeNext : key c (Tuple.sort (key c) (e s)) ≤ key c (Tuple.sort (key c) (e s')) := a1
      have hNextKeyLeLast : key c (Tuple.sort (key c) (e s')) ≤ key c (Tuple.sort (key c) (e s'')) := a2
      omega
    have := binaryEncode_injective hSortedKeyEq
    funext t
    simpa [enumC] using congrFun this (Fintype.equivFin C t)
  · obtain ⟨L, r, hr, hL, hS⟩ := exists_sort_reduction (τ := T) enumC hn
    have hP := flagged_consistency_cost_bound (J := Bool × Fin (n + 1)) (CodeBit := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1)
      (b := 8 * (T + 1)) (by simp) (by rw [pow_succ]; omega) (by simp; omega)
    have h1 := reindex_vars (sum_aux_vars (B := Fin (n + 1) × Fin T) (hasSizeBound.mul hL (hasSizeBound.comp hP hr)))
      fun q : Bool × Fin (n + 1) × C => (q.1, e.symm q.2.1, q.2.2)
    refine hasSizeBound.mono h1 ?_ fun x => ?_
    · simp only [Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_left n hC
      nlinarith [Nat.zero_le (n * T), Nat.zero_le (n * T * T), Nat.zero_le (n * T * T * T), Nat.zero_le (T * T * T)]
    · rw [← hS]
      unfold sortedRowsIndicator
      congr 1
      apply propext
      constructor
      · intro H s t
        simpa using H (e s) t
      · intro H p t
        simpa using H (e.symm p) t

variable {J' Kv : Type} {b s s' : ℕ} {Good : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma HasKeyedPlacementSize.fix_target_keys [Nonempty J] (h : HasKeyedPlacementSize Kv s Good φ) (k : J → Option (Fin b) → F) :
    HasPlacementSize Kv s (Good k) (φ k) := by
  obtain ⟨i⟩ : Nonempty ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv)) := ⟨(.inl (Classical.arbitrary J), .inl none)⟩
  unfold HasKeyedPlacementSize at h
  refine hasSizeBound.mono (hasSizeBound.comp h (g := fun x => Sum.elim x fun q => k q.1 q.2) ?_) le_rfl fun x => rfl
  rintro (j | q)
  · exact ⟨j, id, fun x => rfl⟩
  · exact ⟨i, fun _ => k q.1 q.2, fun x => rfl⟩

lemma HasKeyedPlacementSize.sorted (h : HasKeyedPlacementSize Kv s Good φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : hasSizeBound s' fun x : Bool × J × Option (Fin b) → F =>
      indicator2 (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    HasPlacementSize Kv (card J * (b + 1) + (s' + s)) (fun c => Good (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  classical
  unfold HasKeyedPlacementSize at h
  unfold HasPlacementSize
  have h1 : hasSizeBound s' fun y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F =>
      indicator2 (∀ s t, y (.inr (s, t)) = y (.inl (.inl (σ (fun a t => y (.inl (.inl a, .inl t))) s), .inl t))) :=
    reindex_vars h' (fun
      | (true, s, t) => .inr (s, t)
      | (false, a, t) => .inl (.inl a, .inl t) :
      Bool × J × Option (Fin b) → (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b))
  have e : Fintype.card (J × Option (Fin b)) = card J * (b + 1) := by simp
  rw [← e]
  refine elim_unique_witness (indicator_and h1 h)
    (fun x q => x (.inl (σ (fun a t => x (.inl a, .inl t)) q.1), .inl q.2)) fun x query => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨H1, H2⟩
    obtain rfl : query = fun q => x (.inl (σ (fun a t => x (.inl a, .inl t)) q.1), .inl q.2) :=
      funext fun q => H1 q.1 q.2
    exact ⟨rfl, H2⟩
  · rintro ⟨rfl, H2⟩
    exact ⟨fun _ _ => rfl, H2⟩

end
end AuxiliaryTheory.SignedSumProduct.IndexSet
