/- Reading edition
For 0 < card C ≤ T + 1 and n + 1 ≤ 2 ^ T, builds a HasContiguousFibers permutation
with hasSizeBound graph and derives HasPlacementSize for fixed or permuted keys.
-/

module

public import P.Auxiliary.K.KeyMatchingWithOverflowSlots
import P.Auxiliary.S.SignedReductionsAndSortingChecks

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
  let columnEquiv := (Fintype.equivFin C).symm
  let f := fun (c : J → C → F) (p : Fin (n + 1)) => binaryEncode fun i => c (e.symm p) (columnEquiv i)
  obtain ⟨L, r, h1, h2, h3⟩ := exists_sort_reduction (n := n) columnEquiv hn
  refine ⟨fun c => e.trans ((Tuple.sort (f c)).trans e.symm), fun c s s' s'' l l' k => ?_, ?_⟩
  · have m := Tuple.monotone_sort (f c)
    have k' : f c (Tuple.sort (f c) (e s)) = f c (Tuple.sort (f c) (e s'')) :=
      congrArg (fun r : C → F => binaryEncode fun i => r (columnEquiv i)) k
    have := binaryEncode_injective (le_antisymm ((m l').trans k'.ge) (m l))
    exact funext (columnEquiv.surjective.forall.2 (congrFun this))
  have h4 := flagged_consistency_cost_bound (J := Bool × Fin (n + 1)) (CodeBit := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1) (b := 8 * (T + 1))
    (by simp) (by rw [pow_succ]; omega) (by simp; omega)
  have h5 : hasSizeBound _ (sortedRowsIndicator (n := n + 1) columnEquiv) := hasSizeBound_of_pointwise_eq (sum_aux_vars (h2.mul (h4.comp h1))) h3
  refine (reindex_vars h5 fun y => (y.1, e.symm y.2.1, y.2.2)).mono ?_ fun x => bool_indicator_congr ?_
  · have a1 : (T + 1 + 1) ^ 2 ≤ (2 * (T + 1)) ^ 2 := by gcongr; omega
    have a2 : T + 1 ≤ (T + 1) ^ 3 := Nat.le_self_pow (by simp) _
    have a3 : n * (5 * (card C + T) + 3) ≤ (n + 1) * (13 * (T + 1) ^ 3) := by gcongr <;> omega
    have hMulTLeMulCube : (n + 1) * T ≤ (n + 1) * (T + 1) ^ 3 := by gcongr; omega
    have hScaledIneq := Nat.mul_le_mul_left (2 * (n + 1) * (8 * (T + 1))) a1
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((n + 1) * (T + 1) ^ 3)]
  · simp only [e.symm.surjective.forall, Equiv.trans_apply, Equiv.apply_symm_apply, f]

variable {J' Kv : Type} {b s s' : ℕ} {Good : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma HasKeyedPlacementSize.fix_target_keys [Nonempty J] (h : HasKeyedPlacementSize Kv s Good φ) (k : J → Option (Fin b) → F) :
    HasPlacementSize Kv s (Good k) (φ k) :=
  hasSizeBound.comp h (g := fun x => Sum.elim x fun p => k p.1 p.2) (by rintro (_ | _); exacts [DependsOnOneCoord.coord3 _, DependsOnOneCoord.const _])

lemma HasKeyedPlacementSize.sorted (h : HasKeyedPlacementSize Kv s Good φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : hasSizeBound s' fun x : Bool × J × Option (Fin b) → F =>
      indicator2 (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    HasPlacementSize Kv (card J * (b + 1) + (s' + s)) (fun c => Good (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  have n1 := h'.comp (g := fun (y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F) i =>
    y (cond i.1 (.inr i.2) (.inl (.inl i.2.1, .inl i.2.2)))) fun _ => DependsOnOneCoord.coord3 _
  refine of_size_le (elim_unique_witness (indicator_and n1 h) (fun x i => x (.inl (σ (fun a t => x (.inl a, .inl t)) i.1), .inl i.2))
    fun x u => ?_) (by simp)
  simp only [Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun H => funext fun i => H i.1 i.2, fun H _ _ => congrFun H _⟩).trans (and_congr_right ?_)
  rintro rfl
  rfl

end
end AuxiliaryTheory.SignedSumProduct.IndexSet
