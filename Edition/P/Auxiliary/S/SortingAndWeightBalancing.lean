/- Reading edition
Bounds graph size for binary-key sorting when 2|I| ≤ 2^τ. Under size bounds, permutes A×C in
size Nq²⁰ so |C| times each column weight is at most the total weight plus |C| per selected bit.
-/

module

public import P.Auxiliary.R.RestrictedGraphComplexity
import P.Auxiliary.S.SignedReductionsAndSortingChecks

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.empty2

lemma exists_column_balancing_order (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨fun p => finProdFinEquiv (e p.1, Fintype.equivFin C p.2), fun p q h => by
    simpa [Prod.ext_iff] using Fin.ext h, fun v M a b c => ?_⟩
  rw [Fintype.sum_prod_type_right, ← smul_eq_mul, ← smul_eq_mul, ← card_univ, ← sum_const, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun c' _ => ?_
  rw [← e.symm.sum_comp, ← e.symm.sum_comp fun a => v (a, c')]
  have b := fun i j (h : i < j) => b (e.symm i, c) (e.symm j, c') (by
    have := Nat.mul_le_mul_left (card C) h
    have := (Fintype.equivFin C c).2
    simp [Nat.mul_succ] at *; omega)
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    linarith [sum_le_sum fun (i : Fin n) (_ : i ∈ univ) => b i.castSucc i.succ i.castSucc_lt_succ,
      a (e.symm (.last n), c), (v (e.symm 0, c')).zero_le]

lemma hasGraphSizeBound.exists_binary_sort_permutation {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] {h τ : ℕ}
    (keySeq : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q → binaryEncode (fun b => x (σ x p, keySeq b)) ≤ binaryEncode fun b => x (σ x q, keySeq b)) ∧
    hasGraphSizeBound (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2)) fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  obtain ⟨L, r, h1, h2, h3⟩ := exists_sort_reduction (τ := τ) keySeq (show n + 1 ≤ _ by omega)
  let ρ : Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ → (I × Kv ⊕ I × Kv) ⊕ Fin (n + 1) × Fin τ :=
    Sum.map (fun p => cond p.1 (.inr (o p.2.1, p.2.2)) (.inl (o p.2.1, p.2.2))) id
  let σ := fun x : I × Kv → F => o.toEquiv.permCongr (Tuple.sort fun q => binaryEncode fun b => x (o q, keySeq b))
  refine ⟨σ, fun x p q l => Tuple.monotone_sort (fun q => binaryEncode fun b => x (o q, keySeq b)) (o.symm.strictMono l).le, ?_⟩
  have hp := flagged_consistency_cost_bound (J := Bool × Fin (n + 1)) (CodeBit := Fin τ) (Kv := Kv) (N := 2 * card I) (k := τ)
    (b := card Kv + 3 * τ + h + 4) (by simp [e]) hn (by simp; omega)
  refine hasSizeBound_of_pointwise_eq (of_size_le (sum_aux_vars ((reindex_vars h2 ρ).mul (hp.comp fun i => (h1 i).reindex2 ρ))) ?_) fun z => ?_
  · have := Nat.le_mul_of_pos_right (card I * (card Kv + 3 * τ + h + 4)) (pow_pos τ.succ_pos 2)
    simp only [Fintype.card_prod, Fintype.card_fin, e] at this ⊢
    nlinarith [Nat.zero_le (n * card Kv), Nat.zero_le (n * τ), Nat.zero_le (n * h)]
  refine (bool_indicator_congr ?_).trans ((h3 fun y => z (cond y.1 (.inr (o y.2.1, y.2.2)) (.inl (o y.2.1, y.2.2)))).trans
    (sum_congr rfl fun a _ => ?_))
  · rw [funext_iff, Prod.forall]
    exact o.surjective.forall.trans (by simp [σ])
  · congr <;> ext (_ | _) <;> rfl

lemma hasGraphSizeBound.exists_weight_balancing_permutation {A C I CellLabel WeightLabel : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype CellLabel] [Fintype WeightLabel] {N q τ : ℕ}
    (gridEquiv : A × C ≃ I) (ac : WeightLabel ↪ CellLabel) (h1 : card I * card CellLabel ≤ N) (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × CellLabel → F) → Equiv.Perm I, (∀ (x : I × CellLabel → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (gridEquiv (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card WeightLabel) ∧
      hasGraphSizeBound (N * q ^ 20) fun x (p : I × CellLabel) => x (σ x p.1, p.2) := by
  rcases isEmpty_or_nonempty (I × CellLabel) with hE | hE
  · refine ⟨fun _ => 1, fun x c => ?_, hasSizeBound_of_pointwise_eq representable_one fun x => bool_indicator_of_true (Subsingleton.elim ..)⟩
    rw [sum_eq_zero fun a _ => by
      rw [wt, card_eq_zero, filter_eq_empty_iff]; exact fun s => hE.elim (gridEquiv (a, c), ac s)]
    simp
  have : Nonempty I := hE.map Prod.fst
  have : Nonempty CellLabel := hE.map Prod.snd
  have hI : card I ≤ N := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans h1
  have hS := Fintype.card_le_of_embedding ac
  have hR : card CellLabel ≤ N := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h1
  have hIS : card I * card WeightLabel ≤ N := (Nat.mul_le_mul_left _ hS).trans h1
  have hpos : 0 < card I := Fintype.card_pos
  obtain ⟨f, f1, f2⟩ := exists_column_balancing_order A C
  obtain ⟨σ, s1, s2⟩ := @hasGraphSizeBound.exists_binary_sort_permutation I (CellLabel ⊕ Fin τ) _ (.lift' _ (f1.comp gridEquiv.symm.injective)) _ _ _ τ τ .inr (by omega)
  have hWtFixed : ∀ a : WeightLabel → F, binaryEncode (binaryDecode τ (wt a)) = wt a := fun a => binaryEncode_binaryDecode ((card_le_univ _).trans_lt (by omega))
  let encodeMap := fun (x : I × CellLabel → F) (p : I × (CellLabel ⊕ Fin τ)) =>
    Sum.elim (fun k => x (p.1, k)) (binaryDecode τ (wt fun s => x (p.1, ac s))) p.2
  have hτ : 1 ≤ τ := Nat.pos_of_ne_zero fun o => by rw [o] at h2; omega
  have g1 : hasGraphSizeBound (card I * (card CellLabel + 300 * (card WeightLabel + 1) * (τ + 1))) encodeMap := by
    refine hasSizeBound_of_pointwise_eq (indicator_forall fun p : I => indicator_and
      (circuit_indicator_eq (fun k => .coord3 (.inr (p, .inl k))) fun k => .coord3 (.inl (p, k)))
      (circuit_sum_encodings (a := fun (x : _ ⊕ _ → F) s => padTo τ fun _ : Fin 1 => x (.inl (p, ac s)))
        (fun _ => dependsOnOneCoord_padTo fun _ => .coord3 _) fun t => .coord3 (.inr (p, .inr t)))) fun x => bool_indicator_congr ?_
    have : ∀ a : WeightLabel → F, ∑ s, binaryEncode (padTo τ fun _ : Fin 1 => a s) = wt a := fun a => by
      rw [wt, card_filter]
      exact sum_congr rfl fun s _ => by rw [binaryEncode_padTo hτ]; rcases zmod2_eq_zero_or_one (a s) with e | e <;> rw [e] <;> rfl
    simp only [this, funext_iff, Prod.forall, Sum.forall, encodeMap, Sum.elim_inl, Sum.elim_inr]
    exact forall_congr' fun p => and_congr_right fun _ =>
      ⟨fun h => (congrArg binaryEncode (funext h)).trans (hWtFixed _), fun h => congrFun (eq_binaryDecode_of_encode_eq h)⟩
  refine ⟨fun x => σ (encodeMap x), fun x c => ?_, ((g1.comp s2).comp (hasGraphSizeBound.assembleBits fun p : I × CellLabel =>
    hasGraphSizeBound.graph_size_of_finite_lookup (fun _ : Unit => (p.1, .inl p.2)) fun x => x ())).le ?_ fun _ => rfl⟩
  · refine (f2 (fun p => wt fun s => x (σ (encodeMap x) (gridEquiv p), ac s)) _ (fun p => card_le_univ _)
      (fun p q o => ?_) c).trans_eq ?_
    · rw [← hWtFixed, ← hWtFixed fun s => x (σ _ (gridEquiv q), ac s)]
      exact s1 (encodeMap x) (gridEquiv p) (gridEquiv q) (by change f (gridEquiv.symm (gridEquiv p)) < f (gridEquiv.symm (gridEquiv q)); simpa using o)
    · exact congrArg (· + _) ((gridEquiv.trans (σ _)).sum_comp fun p => wt fun s => x (p, ac s))
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have a1 : card I * (card CellLabel + τ) ≤ N * q := by nlinarith [Nat.mul_le_mul hI (show τ + 1 ≤ q by omega)]
  have a2 : card I * (card CellLabel + 300 * (card WeightLabel + 1) * (τ + 1)) ≤ N * q ^ 2 := by
    have : (601 * (τ + 1)) ≤ q ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left N this, Nat.mul_le_mul_right τ hIS, Nat.mul_le_mul_right τ hI]
  have a3 : card I * (card CellLabel + τ + 3 * τ + τ + 4) ≤ N * q := by
    nlinarith [Nat.mul_le_mul hI (show 5 * τ + 5 ≤ q by omega)]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  calc _ ≤ N * q + (N * q + (N * q ^ 2 + 3000 * (N * q * q ^ 2)) + N * (16 * 2 ^ 1)) := by gcongr; omega
    _ ≤ _ := by have : N * q ≤ N * q ^ 1 := by simp
                nb

end
end AuxiliaryTheory.SignedSumProduct
