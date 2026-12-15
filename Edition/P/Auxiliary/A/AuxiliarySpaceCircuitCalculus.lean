/- Reading edition
Develops closure rules for functions expressible as sums over auxiliary variables of
products of bounded relations, covering products, conjunctions, quantifiers, binary
comparison, and rank-based compaction of selected entries.
-/

module

public import P.Auxiliary.V.ValuationBasedRepresentationSize
import P.Auxiliary.V.ValuationRelationSubstitution

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [V₀ : Val]
lemma boolIndicator_and (p q : Prop) : (indicator2 (p ∧ q) : LaurentPoly) = indicator2 p * indicator2 q := (indicator_mul ..).symm
lemma indicator_forall_eq_prod {J : Type} [Fintype J] (p : J → Prop) : (indicator2 (∀ j, p j) : LaurentPoly) = ∏ j, indicator2 (p j) := (prod_boolIndicator ..).symm
lemma Carry2.sum_indicator_eq_mul {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (indicator2 (p b) : LaurentPoly) = indicator2 q := by
  simp only [h, boolIndicator_and]
  rw [sum_eq_single a (fun b _ hb => by simp [indicator2, hb]) (by simp)]; simp [indicator2]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → LaurentPoly}
lemma Carry2.sum_fun_sum_eq_sum_sum {A B : Type} [Fintype A] [Fintype B] (f : (A ⊕ B → F) → LaurentPoly) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun u => by
    congr 1; funext i; cases i <;> rfl

namespace hasSizeBound
lemma mono (h : hasSizeBound s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : hasSizeBound s' Ψ :=
  let ⟨A, C, a, c, d, f, g, i, j⟩ := h
  ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => e x ▸ j x⟩
lemma comp (h : hasSizeBound s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, DependsOnOneCoord fun x => g x i) : hasSizeBound s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).sub2 fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [LocalRelation.ev_substitution]
  refine sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg c t
  exacts [e _ _, rfl]
lemma val {f g k : (ι → F) → F} (hf : DependsOnOneCoord f) (hg : DependsOnOneCoord g) (hk : DependsOnOneCoord k) (p : F → F → F → LaurentPoly)
    (hp : ∀ a b c, IsSign (p a b c) := by witt_simp) : hasSizeBound 1 fun x => p (f x) (g x) (k x) := by
  choose q hq using hp
  refine comp (Φ := fun v : Fin 3 → F => p (v 0) (v 1) (v 2)) (g := fun x => ![f x, g x, k x])
    ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim .inl fun _ => .inl 0,
      fun _ => .inl fun v => q (v 0) (v 1) (v 2), by simp, by simp, fun x => ?_⟩
    fun i => by fin_cases i <;> assumption
  simp [LocalRelation.ev, hq]
lemma of_has_mono [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.Has2 i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, DependsOnOneCoord (g · k)) : hasSizeBound 1 fun x => SignedSumProduct.mono i (ψ (g x)) := by
  obtain ⟨t, e, hWitnessRelation, hφ⟩ := h
  choose r φ hr using hg
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨Empty, Unit, inferInstance, inferInstance,
    fun _ => Sum.elim (fun _ => .inl i₀) fun k => .inl (Function.extend e r (fun _ => i₀) k),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  simp [LocalRelation.ev, hWitnessRelation, hφ, e.injective.extend_apply, ← hr]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @hasSizeBound V _ s Φ) : @hasSizeBound V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose relRight r e using fun c => LocalRelation.nonempty_lift_int h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), relRight, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun a _ => prod_congr rfl fun c _ => (e c _).symm
lemma lift (H : hasPlainSizeBound s Φ) : hasSizeBound s Φ := lift' (Val.empty_le V₀) H
lemma one2 {f g k : (ι → F) → F} (hf : DependsOnOneCoord f) (hg : DependsOnOneCoord g) (hk : DependsOnOneCoord k) (p : F → F → F → Prop) :
    hasSizeBound 1 fun x => indicator2 (p (f x) (g x) (k x)) := val hf hg hk fun a b c => indicator2 (p a b c)
lemma prod_sum_size {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → LaurentPoly} (h : ∀ j, hasSizeBound (s j) (Φ j)) :
    hasSizeBound (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C one_le_I_two one_le_second_constant arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id (Sigma.mk c.1), fun c => rel c.1 c.2,
    by simpa using sum_le_sum fun j _ => h1 j, by simpa using sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  simp only [h3, Fintype.prod_sum, Fintype.prod_sigma]
  refine Fintype.sum_equiv (Equiv.piCurry fun j (_ : A j) => F).symm _ _ fun a =>
    prod_congr rfl fun j _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg j c t <;> rfl
lemma mul (h : hasSizeBound s Φ) (h' : hasSizeBound s' Ψ) : hasSizeBound (s + s') fun x => Φ x * Ψ x :=
  (prod_sum_size (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by cases b <;> assumption).mono
    (by simp) fun x => by simp
lemma conj2 {p q : (ι → F) → Prop} (h : hasSizeBound s fun x => indicator2 (p x)) (h' : hasSizeBound s' fun x => indicator2 (q x)) :
    hasSizeBound (s + s') fun x => indicator2 (p x ∧ q x) := (h.mul h').mono le_rfl fun _ => (boolIndicator_and _ _).symm
lemma all {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, hasSizeBound s fun x => indicator2 (p j x)) :
    hasSizeBound (Fintype.card J * s) fun x => indicator2 (∀ j, p j x) := (prod_sum_size h).mono (by simp) fun _ => (indicator_forall_eq_prod _).symm
lemma sum2 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → LaurentPoly} (h : hasSizeBound s Φ) :
    hasSizeBound (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, Carry2.sum_fun_sum_eq_sum_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases arg c t with (_ | _) | _ <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : hasSizeBound s fun x => indicator2 (p x)) (f : (ι → F) → B → F) (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    hasSizeBound (Fintype.card B + s) fun x => indicator2 (q x) := h.sum2.mono le_rfl fun x => Carry2.sum_indicator_eq_mul _ (e x)
end hasSizeBound

lemma Carry2.binary_lt_with_carry (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F}, (∀ i, DependsOnOneCoord fun x => a x i) →
    (∀ i, DependsOnOneCoord fun x => b x i) → DependsOnOneCoord ci → DependsOnOneCoord co →
    hasSizeBound (5 * n + 1) fun x => indicator2 (co x = 1 ↔ binaryEncode (a x) < binaryEncode (b x) ∨ binaryEncode (a x) = binaryEncode (b x) ∧ ci x = 1) := by
  induction n with
  | zero => exact fun _ _ hi ho => (hasSizeBound.one2 ho hi hi fun o i _ => o = 1 ↔ i = 1).mono le_rfl fun x => by simp [binaryEncode_eq_sum]
  | succ n ih =>
    intro ι a b ci co ha hb hi ho
    have v : ∀ t, DependsOnOneCoord fun x : ι ⊕ Bool → F => x (.inr t) := fun t => DependsOnOneCoord.coord3 _
    refine (((hasSizeBound.one2 (v false) ((ha 0).reindex2 Sum.inl) ((hb 0).reindex2 Sum.inl) fun e p q => e = p + q).conj2
      (((hasSizeBound.one2 (v false) (v true) (hi.reindex2 Sum.inl) fun e c i => e = 0 → c = i).conj2
        (hasSizeBound.one2 (v false) (v true) ((hb 0).reindex2 Sum.inl) fun e c q => e = 1 → c = q)).conj2
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (fun i => (ha _).reindex2 Sum.inl) (fun i => (hb _).reindex2 Sum.inl) (v true) (ho.reindex2 Sum.inl)))).elim
      (fun x t => cond t (if a x 0 = b x 0 then ci x else b x 0) (a x 0 + b x 0)) fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ c : Fin (n + 1) → F, binaryEncode c = (c 0).val + 2 * binaryEncode fun i => c i.succ := fun c => by
      simp only [binaryEncode_eq_sum, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1; exact sum_congr rfl fun i _ => by ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), funext_iff, Bool.forall_bool, cond]
    generalize (binaryEncode fun i => a x i.succ) = A, (binaryEncode fun i => b x i.succ) = B, a x 0 = p, b x 0 = q, ci x = i,
      u false = y, u true = z
    have k : ∀ p q i y z : F, y = p + q ∧ (y = 0 → z = i) ∧ (y = 1 → z = q) ↔
      y = p + q ∧ z = if p = q then i else q := by decide
    have hIteEqOneIff : ∀ p q i : F, (if p = q then i else q) = 1 ↔ p.val < q.val ∨ p.val = q.val ∧ i = 1 := by decide
    rw [← and_assoc, k]
    refine and_congr_right fun h => iff_congr Iff.rfl ?_
    have := ZMod.val_lt p; have := ZMod.val_lt q
    rw [h.2, hIteEqOneIff]
    by_cases hi : i = 1 <;> simp only [hi, and_true, and_false, or_false] <;> omega

lemma hasSizeBound.concat_binary_lt [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, DependsOnOneCoord fun x => a x i) (hb : ∀ i, DependsOnOneCoord fun x => b x i) (ha' : ∀ i, DependsOnOneCoord fun x => a' x i)
    (hb' : ∀ i, DependsOnOneCoord fun x => b' x i) : hasSizeBound (5 * (n + n') + 3) fun x =>
      indicator2 (binaryEncode (a x) * 2 ^ n' + binaryEncode (a' x) < binaryEncode (b x) * 2 ^ n' + binaryEncode (b' x)) := by
  refine (((Carry2.binary_lt_with_carry n' (fun i => (ha' i).reindex2 Sum.inl) (fun i => (hb' i).reindex2 Sum.inl) (DependsOnOneCoord.const 0)
    (DependsOnOneCoord.coord3 (.inr ()))).conj2 (Carry2.binary_lt_with_carry n (fun i => (ha i).reindex2 Sum.inl) (fun i => (hb i).reindex2 Sum.inl)
    (DependsOnOneCoord.coord3 (.inr ())) (DependsOnOneCoord.const 1))).elim (fun x _ => Comp.indicator2 (binaryEncode (a' x) < binaryEncode (b' x))) fun x u => ?_).mono
    (by simp; omega) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, funext_iff, Unique.forall_iff]
  have k : (u () = 1 ↔ binaryEncode (a' x) < binaryEncode (b' x)) ↔ u () = Comp.indicator2 (binaryEncode (a' x) < binaryEncode (b' x)) :=
    ⟨fun h => by rw [← h, Comp.indicator_eq_one_eq_self], fun h => by rw [h]; simp [Comp.indicator2]⟩
  rw [← k]
  refine and_congr_right fun h => ?_
  have := binaryEncode_lt_two_pow (a' x); have := binaryEncode_lt_two_pow (b' x)
  rw [h]
  show binaryEncode (a x) < binaryEncode (b x) ∨ binaryEncode (a x) = binaryEncode (b x) ∧ binaryEncode (a' x) < binaryEncode (b' x) ↔ _
  rcases lt_trichotomy (binaryEncode (a x)) (binaryEncode (b x)) with l | l | l
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · rw [l]; omega
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega

lemma indicator_eq_one_self (a : F) : indicator2 (a = 1) = a := Comp.indicator_eq_one_eq_self a
lemma auxiliarySpace_iff : hasSizeBound s Φ ↔ ∃ (A natSmulCancels : Type) (_ : Fintype A) (_ : Fintype natSmulCancels) (arg : natSmulCancels → RelationInput → ι ⊕ A)
    (rel : natSmulCancels → LocalRelation), card A ≤ s ∧ card natSmulCancels ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma of_size_le (h : hasSizeBound s Φ) (hs : s ≤ s') : hasSizeBound s' Φ := h.mono hs fun _ => rfl
lemma congr_fun2 (h : hasSizeBound s Φ) (e : ∀ x, Ψ x = Φ x) : hasSizeBound s Ψ := h.mono le_rfl fun x => (e x).symm
lemma reindex_vars (h : hasSizeBound s Φ) (r : ι → κ) : hasSizeBound s fun x => Φ fun i => x (r i) := h.comp fun _ => DependsOnOneCoord.coord3 _
lemma atom_relation {f g k : (ι → F) → F} (hf : DependsOnOneCoord f) (hg : DependsOnOneCoord g) (hk : DependsOnOneCoord k) (p : F → F → F → Prop) :
    hasSizeBound 1 fun x => indicator2 (p (f x) (g x) (k x)) := hasSizeBound.one2 hf hg hk p
lemma prod_uniform {J : Type} [Fintype J] {Φ : J → (ι → F) → LaurentPoly} (h : ∀ j, hasSizeBound s (Φ j)) :
    hasSizeBound (Fintype.card J * s) fun x => ∏ j, Φ j x := of_size_le (hasSizeBound.prod_sum_size h) (by simp)
lemma indicator_and {p q : (ι → F) → Prop} (h : hasSizeBound s fun x => indicator2 (p x)) (h' : hasSizeBound s' fun x => indicator2 (q x)) :
    hasSizeBound (s + s') fun x => indicator2 (p x ∧ q x) := hasSizeBound.conj2 h h'
lemma indicator_forall {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, hasSizeBound s fun x => indicator2 (p j x)) :
    hasSizeBound (Fintype.card J * s) fun x => indicator2 (∀ j, p j x) := hasSizeBound.all h
lemma sum_aux_vars {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → LaurentPoly} (h : hasSizeBound s Φ) :
    hasSizeBound (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.sum2
lemma elim_unique_witness {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : hasSizeBound s fun x => indicator2 (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : hasSizeBound (Fintype.card B + s) fun x => indicator2 (q x) :=
  hasSizeBound.elim h f e

lemma hasGraphSizeBound.use [Fintype κ] {g : (ι → F) → κ → F} (h : hasGraphSizeBound s g) {Φ : (ι ⊕ κ → F) → LaurentPoly} (h' : hasSizeBound s' Φ) :
    hasSizeBound (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  congr_fun2 (sum_aux_vars ((hasSizeBound.lift h).mul h')) fun x => (sum_indicator_eq_mul_right (g x) fun b => Φ (Sum.elim x b)).symm

def growthRate {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def exists_bounded_two_variety_data {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ growthRate S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma rank_lt_card (h : S j) : growthRate S j < #{j | S j} :=
  card_lt_card ⟨fun i hi => by simp at hi ⊢; exact hi.1, fun hh => by simpa [h] using @hh j⟩
lemma rank_injective (h : S i) (h' : S j) (e : growthRate S i = growthRate S j) : i = j := by
  have k : ∀ i j, S i → Fintype.equivFin J i < Fintype.equivFin J j → growthRate S i < growthRate S j := fun i j h l =>
    card_lt_card ⟨fun a ha => by simp at ha ⊢; exact ⟨ha.1, ha.2.trans l⟩,
      fun hh => by simpa [h, l] using @hh i⟩
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with l | l | l
  exacts [absurd e (k _ _ h l).ne, (Equiv.injective _) l, absurd e (k _ _ h' l).ne']
lemma exists_rank_eq {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ growthRate S j = n := by
  have := surj_on_of_inj_on_of_card_le (s := {j | S j}) (t := range #{j | S j}) (fun j _ => growthRate S j)
    (fun a ha => mem_range.2 (rank_lt_card (by simpa using ha)))
    (fun a b ha hb => rank_injective (by simpa using ha) (by simpa using hb)) (by simp) n (mem_range.2 h)
  simpa [eq_comm] using this
lemma compact_at_rank (h : S j) : exists_bounded_two_variety_data S v (growthRate S j) = v j := by
  have : ∃ i, S i ∧ growthRate S i = growthRate S j := ⟨j, h, rfl⟩
  rw [exists_bounded_two_variety_data, dif_pos this, rank_injective this.choose_spec.1 h this.choose_spec.2]
lemma compact_of_card_le {n : ℕ} (h : #{j | S j} ≤ n) : exists_bounded_two_variety_data S v n = 0 :=
  dif_neg fun ⟨_, a, b⟩ => by have := rank_lt_card a; omega
end

end
end AuxiliaryTheory.SignedSumProduct
