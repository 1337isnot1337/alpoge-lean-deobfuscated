/- Reading edition
Encodes vectors by lexicographic keys built from their selected binary prefix, analyzes
layered compare-and-select steps over shifted points, and derives size bounds for gadgets
checking tag-to-value consistency.
-/

module

public import P.Auxiliary.C.ConditionalAndTranslatedRepresentations
public import Q.Analytic.B.BitonicSortingAndKeyConsistency

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι K : Type} [Fintype K] {n : ℕ}

def selectedPoint (u : Fin n ⊕ K → F) : ℕ := binaryEncode fun i => u (.inl i)
def selectByKeyOrder (s : Prop) (u v : Fin n ⊕ K → F) := if s ↔ selectedPoint u < selectedPoint v then u else v
def lexKey (u : Fin n ⊕ K → F) := toLex (selectedPoint u, Fintype.equivFin _ u)
lemma lex_key_eq_iff {u v : Fin n ⊕ K → F} : lexKey u = lexKey v ↔ u = v := by
  simp +contextual [lexKey]

private lemma lex_key_fst_eq_selected (u : Fin n ⊕ K → F) : (ofLex (lexKey u)).1 = selectedPoint u := rfl

private lemma forall_iff_forall_append {T σ : ℕ} (c : BinaryVector (T + σ) → Prop) :
    (∀ p, c p) ↔ ∀ g q, c (Fin.append g q) :=
  ⟨fun h _ _ => h _, fun h p => Fin.append_castAdd_natAdd (f := p) ▸ h _ _⟩

lemma compare_layer_lex_key {u} (l : BinaryVector u × Fin u) (it : BinaryVector u → Fin n ⊕ K → F)
    (h : ∀ p, selectedPoint (it p) = selectedPoint (it (p + l.1)) → it p = it (p + l.1)) :
    compareLayer l (fun p => lexKey (it p)) = fun p => lexKey (selectByKeyOrder (p l.2 = 0) (it p) (it (p + l.1))) := by
  funext p
  simp only [compareLayer, selectByKeyOrder]
  rcases lt_trichotomy (selectedPoint (it p)) (selectedPoint (it (p + l.1))) with e | e | e
  · have : lexKey (it p) ≤ lexKey (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl e)
    by_cases q : p l.2 = 0 <;> simp [q, e, min_eq_left this, max_eq_right this]
  · rw [h p e]; simp
  · have : lexKey (it (p + l.1)) ≤ lexKey (it p) := Prod.Lex.toLex_le_toLex.2 (.inl e)
    by_cases q : p l.2 = 0 <;> simp [q, e.not_gt, min_eq_right this, max_eq_left this]

lemma eq_indicator_iff_one_iff {a : F} {p : Prop} : a = indicator2 p ↔ (a = 1 ↔ p) := by
  unfold indicator2; split_ifs with h <;> simp [h] <;> revert a <;> decide

lemma auxiliary_key_comparator {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : DependsOnOneCoord b) (hu : ∀ k, DependsOnOneCoord (u · k))
    (hWitness : ∀ k, DependsOnOneCoord (v · k)) (ho : ∀ k, DependsOnOneCoord (o · k)) : hasSizeBound (13 * (n + card K + 1)) fun x =>
      indicator2 ((selectedPoint (u x) = selectedPoint (v x) → u x = v x) ∧ o x = selectByKeyOrder (b x = 0) (u x) (v x)) := by
  have L : ∀ {f : (ι → F) → Fin n ⊕ K → F}, (∀ k, DependsOnOneCoord (f · k)) → ∀ k,
      DependsOnOneCoord fun y : ι ⊕ Fin 4 → F => f (fun i => y (.inl i)) k := fun h k => (h k).reindex2 _
  have W (j : Fin 4) : DependsOnOneCoord fun y : ι ⊕ Fin 4 → F => y (.inr j) := DependsOnOneCoord.coord3 _
  have c (i : Fin 4) (t : F) :=
    Carry2.binary_lt_with_carry n (fun k => L hu (.inl k)) (fun k => L hWitness (.inl k)) ((W 0).map fun _ => t) (W i)
  have hZeroNeOne : (0 : F) ≠ 1 := by decide
  refine of_size_le (elim_unique_witness (indicator_and (indicator_and (indicator_and (indicator_and
    (c 0 0) (c 1 1))
    (atom_relation (W 2) (W 0) (W 1) fun r s t => (r = 1 ↔ s ≠ 1 ∧ t = 1)))
    (atom_relation (W 3) (hb.reindex2 Sum.inl) (W 0) fun r s t => (r = 1 ↔ (s = 0 ↔ t = 1))))
    (indicator_forall fun k => indicator_and (indicator_and (atom_relation (W 2) (L hu k) (L hWitness k) fun r s t => r = 1 → s = t)
      (atom_relation (W 3) (L ho k) (L hu k) fun r s t => r = 1 → s = t))
      (atom_relation (W 3) (L ho k) (L hWitness k) fun r s t => r ≠ 1 → s = t)))
    (fun x => ![indicator2 (selectedPoint (u x) < selectedPoint (v x)), indicator2 (selectedPoint (u x) ≤ selectedPoint (v x)), indicator2 (selectedPoint (u x) = selectedPoint (v x)),
      indicator2 (b x = 0 ↔ selectedPoint (u x) < selectedPoint (v x))]) fun x w => ?_)
    (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  eta_reduce
  refine (and_congr_left' ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ?_, ?_⟩).trans (and_congr_right fun h => ?_)
  · rintro rfl; simp [indicator2, selectedPoint, hZeroNeOne]; grind
  · subst h
    by_cases hc : (b x = 0 ↔ selectedPoint (u x) < selectedPoint (v x)) <;> simp [indicator2, hZeroNeOne, selectByKeyOrder, hc, funext_iff] <;> grind
  · funext j; fin_cases j <;> simp [eq_indicator_iff_one_iff, selectedPoint] <;> grind

lemma exists_shifted_layer_test {T σ : ℕ} (ly : List (BinaryVector (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → BinaryVector σ → Fin n ⊕ K → F), (∀ q k, DependsOnOneCoord (it · q k)) → ∃ Θ : (BinaryVector T → ι → F) → LaurentPoly,
    hasTranslationInvariantSize (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = indicator2 (SlotIndex2 (fun a => (ofLex a).1) ly fun p =>
        lexKey (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  rcases isEmpty_or_nonempty (Fin n ⊕ K) with hK | hK
  · have hP (ly : List (BinaryVector (T + σ) × Fin (T + σ))) (f : BinaryVector (T + σ) → Fin n ⊕ K → F) :
        SlotIndex2 (fun a => (ofLex a).1) ly fun p => lexKey (f p) := by
      induction ly generalizing f with
      | nil => trivial
      | cons l gateCoeffs ih => exact ⟨fun p _ => congrArg lexKey (Subsingleton.elim _ _), by
          convert ih f using 1; funext p; simp [compareLayer, Subsingleton.elim (f (p + l.1)) (f p)]⟩
    exact fun {_} _ _ _ => ⟨_, translated_representation_laws.loc representable_one, fun x _ => by simp [hP, bool_indicator_of_true]⟩
  induction ly with
  | nil => exact fun {_} _ _ _ => ⟨_, translated_representation_laws.loc representable_one, fun x _ => by simp [SlotIndex2, bool_indicator_of_true]⟩
  | cons l gateCoeffs ih =>
    intro ι ad it hInput
    obtain ⟨Θ, hΘ, e⟩ := ih (ι := ι ⊕ BinaryVector σ × (Fin n ⊕ K)) (Sum.inl ∘ ad)
      (fun y q k => y (.inr (q, k))) fun _ _ => DependsOnOneCoord.coord3 _
    obtain ⟨l1, hL1⟩ := l
    have : Nonempty (BinaryVector T × (ι ⊕ BinaryVector σ × (Fin n ⊕ K))) := ⟨(0, .inr (0, hK.some))⟩
    have hb (q : BinaryVector σ) : DependsOnOneCoord fun y : BinaryVector T × (ι ⊕ BinaryVector σ × (Fin n ⊕ K)) → F =>
        Fin.append (fun i => y (0, .inl (ad i))) q hL1 := by
      induction hL1 using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [DependsOnOneCoord.coord3 _, DependsOnOneCoord.const _]
    set a : BinaryVector T := fun i => l1 (i.castAdd σ)
    set a' : BinaryVector σ := fun i => l1 (i.natAdd T)
    refine ⟨_, translated_representation_laws.mono (translated_sum_aux (translated_mul (translated_product_of_local (prod_uniform fun q => auxiliary_key_comparator (hb q)
      (fun k => (hInput q k).reindex2 fun i => (0, .inl i))
      (fun k => (hInput (q + a') k).reindex2 fun i => (a, .inl i))
      fun k => DependsOnOneCoord.coord3 (0, .inr (q, k)))) hΘ)) ?_, fun x hx => ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, List.length_cons,
        show card (BinaryVector σ) = 2 ^ σ by simp]
      nlinarith [Nat.zero_le (2 ^ σ)]
    simp only [e, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hx, add_zero, implies_true,
      ← bool_indicator_and, ← indicator_forall_eq_prod]
    refine Carry2.sum_indicator_eq_mul (fun g r => selectByKeyOrder (Fin.append g r.1 hL1 = 0) (it (x g) r.1)
      (it (x (g + a)) (r.1 + a')) r.2) fun b => ?_
    have hl (g : BinaryVector T) (q : BinaryVector σ) : Fin.append g q + l1 = Fin.append (g + a) (q + a') := by
      ext i; induction i using Fin.addCases <;> simp [a, a']
    simp only [SlotIndex2, lex_key_fst_eq_selected, lex_key_eq_iff, forall_iff_forall_append, hl, Fin.append_left, Fin.append_right,
      funext_iff, Prod.forall, forall_and]
    refine ⟨fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h3, h1, ?_⟩, fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h3⟩, ?_⟩⟩ <;>
      simp only [h3, Fin.append_castAdd_natAdd, compare_layer_lex_key (l1, hL1)
        (fun p => it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))
        fun p h => funext (h1 _ _ h)] at h2 ⊢ <;> exact h2

theorem shifted_tag_value_consistency : HasTranslatedTagConsistencyBound := by
  intro ι J CodeBit Kv _ _ _ σ T ad tag val hIndexJ ht hWitness
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨_, translated_representation_laws.loc representable_one, fun x _ => by simp [bool_indicator_of_true]⟩
  set τ := Nat.clog 2 (card J)
  have h2 : 2 ^ τ ≤ 2 * card J := by
    rcases Nat.lt_or_ge 1 (card J) with h | h
    · have h3 : 2 ^ τ.pred < card J := Nat.pow_pred_clog_lt_self one_lt_two h
      have h4 : 0 < τ := Nat.clog_pos one_lt_two h
      rw [← Nat.succ_pred_eq_of_pos h4, Nat.succ_eq_add_one, pow_succ]
      omega
    · simp [τ, show card J = 1 by have := Fintype.card_pos (α := J); omega]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := BinaryVector τ)
    (by simpa using Nat.le_pow_clog one_lt_two (card J))
  obtain ⟨d, hd⟩ : ∃ d : BinaryVector τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, hLy, hs⟩ := sortedRowsIndicator.exists_grouping_perm_with_size_bound (T + τ)
  obtain ⟨Θ, hΘ, hThetaSpec⟩ := exists_shifted_layer_test (n := card CodeBit) (K := Kv) ly ad
    (fun y q => Sum.elim (tag y (d q) ∘ (Fintype.equivFin CodeBit).symm) (val y (d q))) fun q k => by
    cases k <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    exacts [ht _ _, hWitness _ _]
  refine ⟨Θ, translated_representation_laws.mono hΘ ?_, fun x hx => ?_⟩
  · have hL : ly.length ≤ (σ + T + 1) ^ 2 :=
      hLy.trans (Nat.pow_le_pow_left (by have := Nat.clog_le_of_le_pow hIndexJ; omega) 2)
    nlinarith [Nat.mul_le_mul hL (Nat.add_le_add_right (Nat.mul_le_mul_right
      (14 * (card CodeBit + card Kv + 1)) h2) 1), Nat.mul_le_mul_left ((σ + T + 1) ^ 2)
      (Nat.mul_pos Fintype.card_pos (by omega) : 1 ≤ card J * (card CodeBit + card Kv + 1))]
  rw [hThetaSpec x hx, hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  refine bool_indicator_congr ?_
  simp only [lex_key_fst_eq_selected, lex_key_eq_iff, selectedPoint, Sum.elim_inl, binaryEncode_injective.eq_iff, forall_iff_forall_append,
    (Fintype.equivFin CodeBit).symm.surjective.injective_comp_right.eq_iff, Fin.append_left,
    Fin.append_right, funext_iff, Sum.forall, Sum.elim_inr, hd.forall]
  exact forall₄_congr fun g q g' q' => by grind

theorem tag_value_consistency : HasTagConsistencyBound := by
  intro ι J CodeBit Kv _ _ _ σ tag val hIndexJ ht hWitness
  obtain ⟨Θ, hΘ, e⟩ := shifted_tag_value_consistency ι J CodeBit Kv σ 0 Fin.elim0 tag val hIndexJ ht hWitness
  refine of_size_le (congr_fun2 (reindex_vars (local_of_translated hΘ) Prod.snd) fun x => ?_) (by simp)
  dsimp only
  rw [e _ fun _ i => i.elim0]
  simp

end
end AuxiliaryTheory.SignedSumProduct
