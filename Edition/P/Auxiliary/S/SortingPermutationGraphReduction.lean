/- Reading edition
Defines locally sorted permutations, injectively pads row data without changing pair
consistency, and constructs a key-sorting permutation whose graph reduces to a
pair-consistency product with explicit costs.
-/

module

public import P.Auxiliary.R.ReductionCalculusClosureRules
public import P.Auxiliary.S.SignMatrixAndSortingCircuits
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ReductionCalculus
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {I J J' CodeBit Kv SourceIndex : Type}

def HasLocalProductExpansion [LinearOrder I] (f : I → ℕ) (σ : I → I) : Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q

def permuteRows (σ : (I × Kv → F) → Equiv.Perm I) (x : I × Kv → F) (p : I × Kv) : F := x (σ x p.1, p.2)

def tensorPow_regroup (e : J → J') (f : SourceIndex → Kv) (y : J × ((Bool ⊕ CodeBit) ⊕ Kv) → F)
    (p : J' × ((Bool ⊕ CodeBit) ⊕ SourceIndex)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma reindexed_apply {e : J → J'} (he : e.Injective) (f : SourceIndex → Kv) (y : J × ((Bool ⊕ CodeBit) ⊕ Kv) → F)
    (j k) :
    tensorPow_regroup e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ j', e j' = e j := ⟨j, rfl⟩
  simp only [tensorPow_regroup, o, dite_true, he o.choose_spec]

lemma pair_consistency_indicator_reindex {e : J → J'} (he : e.Injective) {f : SourceIndex → Kv} (hf : f.Surjective)
    (y : J × ((Bool ⊕ CodeBit) ⊕ Kv) → F) :
    pairConsistencyIndicator y = pairConsistencyIndicator (tensorPow_regroup e f y) := by
  rw [pair_indicator_eq_prod_of_embedding (K := Unit) (fun _ p => y (p.1, p.2.map id f)) (tensorPow_regroup e f y) (fun _ => e) ?_ ?_,
    Fintype.prod_unique]
  · simp only [pairConsistencyIndicator, Sum.map_inl, Sum.map_inr, id_eq, hf.forall]
  · intro j h
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, by simpa [reindexed_apply he] using h, rfl⟩
    · simp [tensorPow_regroup, o] at h
  · intro _ i _
    refine ⟨fun b => reindexed_apply he f y i _, fun k => reindexed_apply he f y i _, fun _ _ _ => rfl,
      fun j _ => ⟨fun h => he h, by simp only [reindexed_apply he, Sum.map_inl, id_eq]⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma sortGraph_reduction [Nonempty Kv] (equivC : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ)
    (hWitness : card Kv ≤ v) :
    Reduces (N * (5 * (h + τ) + 3)) (N * τ) (sortedRowsIndicator (n := n + 1) equivC)
      (pairConsistencyIndicator (J := Fin (2 * N)) (CodeBit := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, hr, hL, sg, e⟩ := exists_signed_sort_reduction (τ := τ) equivC (hn.trans hN)
  obtain ⟨e1⟩ :=
    Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
      (by simp; omega)
  obtain ⟨e2⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using hWitness)
  refine Reduces.target (Reduces.mono ⟨_, inferInstance, L, r, by simp, hL, sg, hr, e⟩
    (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ hn)) (tensorPow_regroup e1 (Function.invFun e2))
    (fun _ => DependsOnOneCoord.dite2 (fun _ => .coord3 _) fun _ => .const 0)
    (pair_consistency_indicator_reindex e1.injective (Function.invFun_surjective e2.injective))

lemma exists_sorting_permutation [Nonempty I] [Nonempty Kv] (equivC : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ)
    (hWitness : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, HasLocalProductExpansion (fun p => binaryEncode fun b => x (p, equivC b)) (σ x)) ∧
      GraphReduces (N * (5 * (h + τ) + 3)) (N * τ) (permuteRows σ)
        (pairConsistencyIndicator (J := Fin (2 * N)) (CodeBit := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, hn⟩ : ∃ n, card I = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let o := monoEquivOfFin I hn
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => binaryEncode fun b => x (o q, equivC b)),
    fun x p q hpq => ?_, ?_⟩
  · obtain ⟨m, st⟩ :=
      Tuple.eq_sort_iff.mp (rfl : Tuple.sort (fun q => binaryEncode fun b => x (o q, equivC b)) = _)
    have hab : o.symm p < o.symm q := o.symm.lt_iff_lt.mpr hpq
    simp only [Equiv.permCongr_apply]
    rcases (m hab.le).lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h, o.lt_iff_lt.mpr (st _ _ hab h)⟩
  · unfold GraphReduces
    refine ((sortGraph_reduction (n := n) equivC (by omega) hN hWitness).comp
      (fun x (z : Bool × Fin (n + 1) × Kv) =>
        x (cond z.1 (.inr (o z.2.1, z.2.2)) (.inl (o z.2.1, z.2.2))))
      fun _ => .coord3 _).congr fun x => bool_indicator_congr ?_
    simp [funext_iff, permuteRows, o.surjective.forall]

end
end AuxiliaryTheory.SignedSumProduct.ReductionCalculus
