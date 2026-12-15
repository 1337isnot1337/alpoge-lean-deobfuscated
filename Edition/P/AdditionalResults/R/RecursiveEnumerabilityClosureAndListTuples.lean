/- Reading edition
Establishes closure of recursively enumerable predicates under conjunction, disjunction,
composition, existential projection, bounded list and finite universal quantification, and
uniformization, and defines computable fixed-length tuple lists over a base list.
-/

import P.AdditionalResults.C.ComputableFunctionClosureRules

namespace Computable2.ComputableAlg

open Nat.Partrec tailComplementSum

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem rePred_exists_monotone_stages {p : A → Prop} (hp : REPred p) :
    ∃ q : A × ℕ → Prop, ComputablePred q ∧ (∀ a n n', n ≤ n' → q (a, n) → q (a, n')) ∧
      ∀ a, p a ↔ ∃ n, q (a, n) := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hp
  have hd : ∀ a, (c.eval (Encodable.encode a)).Dom ↔ p a := by
    intro a
    rw [hc]
    simp [Part.dom_iff_mem, Part.mem_assert_iff]
  refine ⟨fun x => (Code.evaln x.2 c (Encodable.encode x.1)).isSome = true, ?_, ?_, ?_⟩
  · exact ComputablePred.computable_iff.2 ⟨_, Primrec.to_comp (Primrec.option_isSome.comp
      (Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.const c)).pair
        (Primrec.encode.comp Primrec.fst)))), rfl⟩
  · intro a n n' h h'
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h'
    exact Option.isSome_iff_exists.2 ⟨y, Code.evaln_mono h hy⟩
  · intro a
    rw [← hd, Part.dom_iff_mem]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨t, ht⟩ := Code.evaln_complete.1 hy
      exact ⟨t, Option.isSome_iff_exists.2 ⟨y, ht⟩⟩
    · rintro ⟨t, ht⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ht
      exact ⟨y, Code.evaln_sound hy⟩

theorem rePred_exists_nat_of_computablePred {q : A × ℕ → Prop} (hq : ComputablePred q) : REPred fun a => ∃ n, q (a, n) := by
  classical
  have h : Partrec fun a => Nat.rfind fun n => Part.some (decide (q (a, n))) :=
    Partrec.rfind hq.decide.partrec
  refine h.dom_re.of_eq fun a => Nat.rfind_dom.trans ?_
  simp

theorem rePred_exists_of_computablePred {q : A × B → Prop} (hq : ComputablePred q) : REPred fun a => ∃ b, q (a, b) := by
  have hP : ComputablePred fun x : A × ℕ =>
      ∃ b ∈ (Encodable.decode x.2 : Option B).toList, q (x.1, b) :=
    pred_exists_mem_list (r := fun (x : A × ℕ) b => q (x.1, b))
      (pred_comp hq (g := fun y : (A × ℕ) × B => (y.1.1, y.2)) (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  refine (rePred_exists_nat_of_computablePred hP).of_eq fun a => ⟨fun ⟨_, b, _, h⟩ => ⟨b, h⟩, fun ⟨b, h⟩ => ?_⟩
  exact ⟨Encodable.encode b, b, by simp, h⟩

theorem rePred_and {p q : A → Prop} (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∧ q a := by
  obtain ⟨P, h1, h2, h3⟩ := rePred_exists_monotone_stages hp
  obtain ⟨Q, encode_nat3, encode_add, encode_mul⟩ := rePred_exists_monotone_stages hq
  refine (rePred_exists_nat_of_computablePred (pred_and h1 encode_nat3)).of_eq fun a => ?_
  rw [h3, encode_mul]
  exact ⟨fun ⟨n, h, k⟩ => ⟨⟨n, h⟩, n, k⟩, fun ⟨⟨n, h⟩, n', k⟩ =>
    ⟨max n n', h2 _ _ _ (le_max_left _ _) h, encode_add _ _ _ (le_max_right _ _) k⟩⟩

theorem rePred_or {p q : A → Prop} (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∨ q a := by
  obtain ⟨P, h1, -, h3⟩ := rePred_exists_monotone_stages hp
  obtain ⟨Q, encode_nat3, -, encode_mul⟩ := rePred_exists_monotone_stages hq
  refine (rePred_exists_nat_of_computablePred (pred_or h1 encode_nat3)).of_eq fun a => ?_
  rw [h3, encode_mul, exists_or]

theorem rePred_comp {p : A → Prop} (hp : REPred p) {g : B → A} (hg : Computable g) :
    REPred fun b => p (g b) :=
  Partrec.comp hp hg

theorem re_pred_exists {p : A × B → Prop} (hp : REPred p) : REPred fun a => ∃ b, p (a, b) := by
  obtain ⟨P, h1, -, h3⟩ := rePred_exists_monotone_stages hp
  refine (rePred_exists_of_computablePred (pred_comp h1 (g := fun x : A × B × ℕ => ((x.1, x.2.1), x.2.2))
    (by fun_prop))).of_eq fun a => ?_
  simp [h3]

theorem re_pred_forall_mem_list {p : A × B → Prop} (hp : REPred p) {l : A → List B} (hl : Computable l) :
    REPred fun a => ∀ b ∈ l a, p (a, b) := by
  obtain ⟨P, h1, h2, h3⟩ := rePred_exists_monotone_stages hp
  have h : ComputablePred fun x : A × ℕ => ∀ b ∈ l x.1, P ((x.1, b), x.2) :=
    pred_forall_mem_list (r := fun (x : A × ℕ) b => P ((x.1, b), x.2))
      (pred_comp h1 (g := fun y : (A × ℕ) × B => ((y.1.1, y.2), y.1.2)) (by fun_prop)) (by fun_prop)
  refine (rePred_exists_nat_of_computablePred h).of_eq fun a => ⟨fun ⟨n, hn⟩ b hb => (h3 _).2 ⟨n, hn b hb⟩, ?_⟩
  show (∀ b ∈ l a, p (a, b)) → ∃ n, ∀ b ∈ l a, P ((a, b), n)
  induction l a with
  | nil => exact fun _ => ⟨0, by simp⟩
  | cons b L ih =>
    intro H
    obtain ⟨n, hn⟩ := ih fun b hb => H b (List.mem_cons_of_mem _ hb)
    obtain ⟨n', hn'⟩ := (h3 _).1 (H b List.mem_cons_self)
    refine ⟨max n n', fun b' hb' => ?_⟩
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact h2 _ _ _ (le_max_right _ _) hn'
    · exact h2 _ _ _ (le_max_left _ _) (hn _ hb')

theorem re_pred_forall_finite {ι : Type} [Finite ι] {r : ι → A → Prop} (hr : ∀ i, REPred (r i)) :
    REPred fun a => ∀ i, r i a := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, REPred fun a => ∀ i ∈ s, r i a from
    (this Finset.univ).of_eq fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (pred_eq (const 0) (const 0)).to_re.of_eq fun _ => by simp
  | insert i s _ ih => exact (rePred_and (hr i) ih).of_eq fun _ => by simp

theorem rePred_exists_computable_choice {r : A × B → Prop} (hr : REPred r) (h : ∀ a, ∃ b, r (a, b)) :
    ∃ f : A → B, Computable f ∧ ∀ a, r (a, f a) := by
  classical
  obtain ⟨P, h1, -, h3⟩ := rePred_exists_monotone_stages hr
  let Q : A → ℕ → Prop := fun a n =>
    ∃ b ∈ (Encodable.decode n : Option (B × ℕ)).toList, P ((a, b.1), b.2)
  have hQ : ComputablePred fun x : A × ℕ => Q x.1 x.2 :=
    pred_exists_mem_list (r := fun (x : A × ℕ) (b : B × ℕ) => P ((x.1, b.1), b.2))
      (pred_comp h1 (g := fun y : (A × ℕ) × B × ℕ => ((y.1.1, y.2.1), y.2.2)) (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, Q a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    obtain ⟨n, hn⟩ := (h3 _).1 hb
    exact ⟨Encodable.encode (b, n), (b, n), by simp, hn⟩
  choose f encode_nat3 encode_add using fun a => Nat.find_spec (ex a)
  have hf : Computable f := Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hQ ex)).of_eq fun a => by simpa using encode_nat3 a)
  exact ⟨fun a => (f a).1, by fun_prop, fun a => (h3 _).2 ⟨_, encode_add a⟩⟩

def listsOfLength {C : Type} (l : List C) (n : ℕ) : List (List C) :=
  (fun L => l.flatMap fun a => L.map fun x => a :: x)^[n] [[]]

theorem mem_listsOfLength_iff {C : Type} {l : List C} {n : ℕ} {x : List C} :
    x ∈ listsOfLength l n ↔ x.length = n ∧ ∀ a ∈ x, a ∈ l := by
  induction n generalizing x with
  | zero => cases x <;> simp [listsOfLength]
  | succ n ih =>
    have : listsOfLength l (n + 1) = l.flatMap fun a => (listsOfLength l n).map fun x => a :: x := by
      simp [listsOfLength, Function.iterate_succ_apply']
    rw [this]
    cases x with
    | nil => simp
    | cons a x => simp [ih]; tauto

@[fun_prop] theorem computable_listsOfLength {l : A → List B} {n : A → ℕ} (hl : Computable l)
    (hn : Computable n) : Computable fun a => listsOfLength (l a) (n a) :=
  iterate (h := fun a (L : List (List B)) => (l a).flatMap fun b => L.map fun x => b :: x)
    (by fun_prop) hn (const _)

end Computable2.ComputableAlg
