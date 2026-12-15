/- Reading edition
Defines key consistency and interval consistency for flagged rows, tracks the last active
predecessor, and shows checking only adjacent active pairs suffices, yielding a cheaply
computable indicator.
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

variable {I I' CodeBit Kv : Type} {n : ℕ}

def IsKeyConsistent (X : I → CodeBit ⊕ Option Kv → F) : Prop :=
  ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 → (∀ t, X p (.inl t) = X q (.inl t)) →
    ∀ k, X p (.inr k) = X q (.inr k)

def ActiveFibersConvex [LT I] (T : CodeBit → Prop) (X : I → CodeBit ⊕ Option Kv → F) : Prop :=
  ∀ p q u, p < q → q < u → X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
  (∀ t, T t → X p (.inl t) = X u (.inl t)) → ∀ t, T t → X p (.inl t) = X q (.inl t)

def lastActive (X : Fin (n + 1) → CodeBit ⊕ Option Kv → F) : Fin (n + 1) → Fin (n + 1) :=
  Fin.induction 0 fun p l => if X p.succ (.inr none) = 1 then p.succ else l

section
variable (X : Fin (n + 1) → CodeBit ⊕ Option Kv → F)

lemma lastActive_zero : lastActive X 0 = 0 := rfl
lemma lastActive_succ (p : Fin n) :
    lastActive X p.succ = if X p.succ (.inr none) = 1 then p.succ else lastActive X p.castSucc := rfl

lemma lastActive_spec (q : Fin (n + 1)) :
    lastActive X q ≤ q ∧ ∀ p ≤ q, X p (.inr none) = 1 → p ≤ lastActive X q ∧ X (lastActive X q) (.inr none) = 1 := by
  induction q using Fin.induction with
  | zero => simp [lastActive_zero, Fin.le_zero_iff]
  | succ q ih =>
    rw [lastActive_succ]
    split_ifs with hq
    · exact ⟨le_rfl, fun p hp _ => ⟨hp, hq⟩⟩
    · exact ⟨ih.1.trans Fin.castSucc_lt_succ.le, fun p hp h =>
        ih.2 p (Fin.le_castSucc_iff.2 (hp.lt_of_ne fun e => hq (e ▸ h))) h⟩

def IsCompatible2 : Prop := ∀ p : Fin n, IsKeyConsistent fun c : Bool => X (cond c p.succ (lastActive X p.castSucc))

lemma adjacent_iff_key_consistent (c : ActiveFibersConvex (fun _ => True) X) : IsCompatible2 X ↔ IsKeyConsistent X := by
  refine ⟨fun h => ?_, fun h p a b => h _ _⟩
  suffices key : ∀ q p, p ≤ q → X p (.inr none) = 1 → X q (.inr none) = 1 →
      (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k) from
    fun p q hp hq ht k => (le_total p q).elim (key q p · hp hq ht k)
      fun e => (key p q e hq hp (fun t => (ht t).symm) k).symm
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro p hpq hp hq ht k
    obtain rfl | hlt := hpq.eq_or_lt
    · rfl
    obtain rfl | ⟨q, rfl⟩ := Fin.eq_zero_or_eq_succ q
    · simp at hlt
    obtain ⟨witness, hl⟩ := (lastActive_spec X q.castSucc).2 p (Fin.le_castSucc_iff.2 hlt) hp
    have hlq := (lastActive_spec X q.castSucc).1.trans_lt Fin.castSucc_lt_succ
    have hk t : X p (.inl t) = X (lastActive X q.castSucc) (.inl t) :=
      witness.eq_or_lt.elim (· ▸ rfl) fun e => c p _ _ e hlq hp hl hq (fun t _ => ht t) t trivial
    exact (ih _ hlq p witness hp hl hk k).trans
      (h q false true hl hq (fun t => (hk t).symm.trans (ht t)) k)

lemma eq_lastActive_iff (U : Fin (n + 1) → CodeBit ⊕ Option Kv → F) :
    (∀ p, U p = X (lastActive X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun h => by simp +contextual [h, lastActive_succ, lastActive_zero], fun ⟨h0, hs⟩ p => ?_⟩
  induction p using Fin.induction with
  | zero => exact h0
  | succ p ih =>
    funext i
    rw [lastActive_succ]
    split_ifs with hp <;> simp [hs, hp, ih]
end

variable [Fintype CodeBit] [Fintype Kv]

lemma key_consistency_indicator_bound {ι : Type} (u : Bool → CodeBit ⊕ Option Kv → ι) :
    hasPlainSizeBound (10 ^ 6 * (card CodeBit + card Kv + 2)) fun x => indicator2 (IsKeyConsistent fun c i => x (u c i)) := by
  refine of_size_le (congr_fun2 (conditional_rule _ _ _ _ (DependsOnOneCoord.coord3 (u true (.inr none))) <|
    conditional_rule _ _ _ _ (DependsOnOneCoord.coord3 (u false (.inr none))) <|
    reindex_vars (deduction_cost_bound (σ := 1) (by simp)) fun p => u p.1 p.2) fun x => ?_) (by simp; omega)
  split_ifs <;> simp_all [IsKeyConsistent, Deduction2]

lemma sizeBound_adjacentConsistency : hasPlainSizeBound (10 ^ 7 * ((n + 1) * (card CodeBit + card Kv + 1)))
    fun x : Fin (n + 1) × (CodeBit ⊕ Option Kv) → F => indicator2 (IsCompatible2 x.curry) := by
  refine of_size_le (elim_unique_witness (B := Fin (n + 1) × (CodeBit ⊕ Option Kv))
    (indicator_and (indicator_and (circuit_indicator_eq (f := fun y i => y (.inr (0, i))) (g := fun y i => y (.inl (0, i)))
      (fun _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.coord3 _) (indicator_forall fun p : Fin n => indicator_forall fun i =>
        indicator_and (atom_relation (DependsOnOneCoord.coord3 (.inl (p.succ, .inr none))) (DependsOnOneCoord.coord3 (.inr (p.succ, i)))
          (DependsOnOneCoord.coord3 (.inl (p.succ, i))) fun a b c => a = 1 → b = c)
        (atom_relation (DependsOnOneCoord.coord3 (.inl (p.succ, .inr none))) (DependsOnOneCoord.coord3 (.inr (p.succ, i)))
          (DependsOnOneCoord.coord3 (.inr (p.castSucc, i))) fun a b c => a ≠ 1 → b = c)))
      (indicator_forall fun p : Fin n => key_consistency_indicator_bound fun c i => cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))))
    (fun x pi => x (lastActive x.curry pi.1, pi.2)) fun x b => ?_) ?_
  · have e := eq_lastActive_iff x.curry b.curry
    constructor
    · rintro ⟨h1, h2⟩
      obtain rfl : b = _ := funext fun pi => congrFun (e.2 h1 pi.1) pi.2
      exact ⟨rfl, fun p => by simpa [IsKeyConsistent] using h2 p⟩
    · rintro ⟨rfl, h⟩
      exact ⟨e.1 fun p => rfl, fun p => by simpa [IsKeyConsistent] using h p⟩
  · simp
    nlinarith

lemma exists_sorted_consistency_circuit [Fintype I] [LinearOrder I] [Nonempty I] : ∃ Φ : (I × (CodeBit ⊕ Option Kv) → F) → LaurentPoly,
    hasPlainSizeBound (10 ^ 7 * (card I * (card CodeBit + card Kv + 1))) Φ ∧ (∀ x, IsSign (Φ x)) ∧
    ∀ x, ActiveFibersConvex (fun _ => True) x.curry → Φ x = indicator2 (IsKeyConsistent x.curry) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := I))
  let o := monoEquivOfFin I hn
  rw [hn]
  refine ⟨_, reindex_vars sizeBound_adjacentConsistency (Prod.map o id), fun _ => IsSign.indicator2 _,
    fun x hx => bool_indicator_congr ?_⟩
  exact (adjacent_iff_key_consistent (fun p k => x (o p, k)) fun p q u h h' =>
    hx _ _ _ (o.lt_iff_lt.2 h) (o.lt_iff_lt.2 h')).trans
    ⟨fun H p q => by simpa using H (o.symm p) (o.symm q), fun H p q => H (o p) (o q)⟩

end
end AuxiliaryTheory.SignedSumProduct.ReductionCalculus
