/- Reading edition
Defines computably representable families of field terms and first-order predicates over
valued-subfield structures, establishes closure under arithmetic, connectives, and
quantifiers, and proves that the model axiom scheme is computably expressible.
-/

import P.AdditionalResults.C.ComputableAlgebraicNumbersAndPadicFormulas

namespace Computable2.FirstOrder2

abbrev TermFamily (A : Type) := A → ∀ (Ω : Type) [Field Ω], (ℕ → Ω) → Ω

abbrev FormulaFamily (A : Type) := A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → (ℕ → Ω) → Prop

variable {A B : Type} [Primcodable A] [Primcodable B]

def IsComputableTerm (F : TermFamily A) : Prop :=
  ∃ t : A → FieldTerm, Computable (fun a => (t a).centeredMatrixOfCode) ∧
    ∀ (a : A) (Ω : Type) [Field Ω] (v : ℕ → Ω), F a Ω v = (t a).eval v

namespace IsComputableTerm

variable {F G : TermFamily A}

theorem congr8 (h : IsComputableTerm F) (e : ∀ a Ω [Field Ω] v, F a Ω v = G a Ω v) : IsComputableTerm G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a Ω _ v => (e a Ω v).symm.trans (h a Ω v)⟩

theorem comp (h : IsComputableTerm F) {g : B → A} (hg : Computable g) : IsComputableTerm fun b Ω _ v => F (g b) Ω v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a Ω _ v => h _ Ω v⟩

theorem coord3 {i : A → ℕ} (hi : Computable i) : IsComputableTerm fun a _ _ v => v (i a) :=
  ⟨fun a => .var (i a), tailComplementSum.computable_natPair (Computable.const 0) hi, fun _ _ _ _ => rfl⟩

theorem exists_aux_bound_of_ack_estimates {i : A → ℕ} (hi : Computable i) : IsComputableTerm fun a Ω _ _ => (i a : Ω) :=
  ⟨fun a => .nat (i a), tailComplementSum.computable_natPair (Computable.const 1) hi, fun _ _ _ _ => rfl⟩

theorem add (h : IsComputableTerm F) (h' : IsComputableTerm G) : IsComputableTerm fun a Ω _ v => F a Ω v + G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .add (t a) (s a), tailComplementSum.computable_natPair (Computable.const 2) (tailComplementSum.computable_natPair ht hs),
    fun a Ω _ v => by simp only [h, h', FieldTerm.eval]⟩

theorem mul (h : IsComputableTerm F) (h' : IsComputableTerm G) : IsComputableTerm fun a Ω _ v => F a Ω v * G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), tailComplementSum.computable_natPair (Computable.const 3) (tailComplementSum.computable_natPair ht hs),
    fun a Ω _ v => by simp only [h, h', FieldTerm.eval]⟩

theorem neg2 (h : IsComputableTerm F) : IsComputableTerm fun a Ω _ v => -F a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), tailComplementSum.computable_natPair (Computable.const 4) ht,
    fun a Ω _ v => by simp only [h, FieldTerm.eval]⟩

theorem inv2 (h : IsComputableTerm F) : IsComputableTerm fun a Ω _ v => (F a Ω v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), tailComplementSum.computable_natPair (Computable.const 5) ht,
    fun a Ω _ v => by simp only [h, FieldTerm.eval]⟩

theorem sub2 (h : IsComputableTerm F) (h' : IsComputableTerm G) : IsComputableTerm fun a Ω _ v => F a Ω v - G a Ω v :=
  (h.add h'.neg2).congr8 fun _ _ _ _ => (sub_eq_add_neg _ _).symm

theorem isBetweenAt_of_affine (h : IsComputableTerm F) (h' : IsComputableTerm G) : IsComputableTerm fun a Ω _ v => F a Ω v / G a Ω v :=
  (h.mul h'.inv2).congr8 fun _ _ _ _ => (div_eq_mul_inv _ _).symm

theorem zero29 : IsComputableTerm fun (_ : A) Ω _ _ => (0 : Ω) :=
  (exists_aux_bound_of_ack_estimates (Computable.const 0)).congr8 fun _ _ _ _ => Nat.cast_zero

theorem one2 : IsComputableTerm fun (_ : A) Ω _ _ => (1 : Ω) :=
  (exists_aux_bound_of_ack_estimates (Computable.const 1)).congr8 fun _ _ _ _ => Nat.cast_one

theorem list_sum {F : TermFamily (A × B)} (h : IsComputableTerm F) {l : A → List B} (hl : Computable l) :
    IsComputableTerm fun a Ω _ v => ((l a).map fun b => F (a, b) Ω v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (tailComplementSum.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).centeredMatrixOfCode s))
      (s := fun _ => (FieldTerm.nat 0).centeredMatrixOfCode)
      (tailComplementSum.computable_natPair (Computable.const 2) (tailComplementSum.computable_natPair
        (ht.comp (Computable.fst.pair (tailComplementSum.toPaired Computable.snd))) (tailComplementSum.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [FieldTerm.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem list_prod3 {F : TermFamily (A × B)} (h : IsComputableTerm F) {l : A → List B} (hl : Computable l) :
    IsComputableTerm fun a Ω _ v => ((l a).map fun b => F (a, b) Ω v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (tailComplementSum.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).centeredMatrixOfCode s))
      (s := fun _ => (FieldTerm.nat 1).centeredMatrixOfCode)
      (tailComplementSum.computable_natPair (Computable.const 3) (tailComplementSum.computable_natPair
        (ht.comp (Computable.fst.pair (tailComplementSum.toPaired Computable.snd))) (tailComplementSum.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [FieldTerm.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem pow (h : IsComputableTerm F) {n : A → ℕ} (hn : Computable n) : IsComputableTerm fun a Ω _ v => F a Ω v ^ n a :=
  (list_prod3 (h.comp (Computable.fst (β := ℕ))) (tailComplementSum.computable_list_range4 hn)).congr8 fun _ _ _ _ => by simp

theorem sum_range3 {F : A → TermFamily ℕ} {n : A → ℕ} (hn : Computable n)
    (h : IsComputableTerm fun (x : A × ℕ) Ω _ v => F x.1 x.2 Ω v) :
    IsComputableTerm fun a Ω _ v => ∑ i ∈ Finset.range (n a), F a i Ω v :=
  (list_sum h (tailComplementSum.computable_list_range4 hn)).congr8 fun _ _ _ _ => rfl

theorem fintype_sum2 {ι : Type} [Fintype ι] {F : ι → TermFamily A} (h : ∀ i, IsComputableTerm (F i)) :
    IsComputableTerm fun a Ω _ v => ∑ i, F i a Ω v := by
  classical
  suffices ∀ s : Finset ι, IsComputableTerm fun a Ω _ v => ∑ i ∈ s, F i a Ω v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact zero29
  | insert i s hi ih => exact ((h i).add ih).congr8 fun _ _ _ _ => by rw [Finset.sum_insert hi]

end IsComputableTerm

def IsComputablyDefinable (R : FormulaFamily A) : Prop :=
  ∃ φ : A → ValuedFieldFormula, Computable (fun a => (φ a).centeredMatrixOfCode) ∧
    ∀ (a : A) (Ω : Type) [Field Ω] (P O : Set Ω) (v : ℕ → Ω), R a Ω P O v ↔ (φ a).realize3 P O v

namespace IsComputablyDefinable

variable {F G : TermFamily A} {R S : FormulaFamily A}

theorem of_iff (h : IsComputablyDefinable R) (e : ∀ a Ω [Field Ω] P O v, R a Ω P O v ↔ S a Ω P O v) : IsComputablyDefinable S := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a Ω _ P O v => (e ..).symm.trans (h ..)⟩

theorem eq (h : IsComputableTerm F) (h' : IsComputableTerm G) : IsComputablyDefinable fun a Ω _ _ _ v => F a Ω v = G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), tailComplementSum.computable_natPair (Computable.const 0) (tailComplementSum.computable_natPair ht hs),
    fun a Ω _ P O v => by simp only [h, h', ValuedFieldFormula.realize3]⟩

theorem base_proof (h : IsComputableTerm F) : IsComputablyDefinable fun a Ω _ P _ v => F a Ω v ∈ P := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .base (t a), tailComplementSum.computable_natPair (Computable.const 1) ht,
    fun a Ω _ P O v => by simp only [h, ValuedFieldFormula.realize3]⟩

theorem int (h : IsComputableTerm F) : IsComputablyDefinable fun a Ω _ _ O v => F a Ω v ∈ O := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .int (t a), tailComplementSum.computable_natPair (Computable.const 2) ht,
    fun a Ω _ P O v => by simp only [h, ValuedFieldFormula.realize3]⟩

theorem negation (h : IsComputablyDefinable R) : IsComputablyDefinable fun a Ω _ P O v => ¬ R a Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), tailComplementSum.computable_natPair (Computable.const 3) hφ,
    fun a Ω _ P O v => by simp only [h, ValuedFieldFormula.realize3]⟩

theorem conj2 (h : IsComputablyDefinable R) (h' : IsComputablyDefinable S) : IsComputablyDefinable fun a Ω _ P O v => R a Ω P O v ∧ S a Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), tailComplementSum.computable_natPair (Computable.const 4) (tailComplementSum.computable_natPair hφ hψ),
    fun a Ω _ P O v => by simp only [h, h', ValuedFieldFormula.realize3]⟩

theorem or2 (h : IsComputablyDefinable R) (h' : IsComputablyDefinable S) : IsComputablyDefinable fun a Ω _ P O v => R a Ω P O v ∨ S a Ω P O v :=
  (h.negation.conj2 h'.negation).negation.of_iff fun _ _ _ _ _ _ => by tauto

theorem imp4 (h : IsComputablyDefinable R) (h' : IsComputablyDefinable S) : IsComputablyDefinable fun a Ω _ P O v => R a Ω P O v → S a Ω P O v :=
  (h.conj2 h'.negation).negation.of_iff fun _ _ _ _ _ _ => by tauto

theorem ex {R : A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → Ω → (ℕ → Ω) → Prop}
    (h : IsComputablyDefinable fun a Ω _ P O v => R a Ω P O (v 0) fun i => v (i + 1)) :
    IsComputablyDefinable fun a Ω _ P O v => ∃ x, R a Ω P O x v := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨fun a => .ex (φ a), tailComplementSum.computable_natPair (tailComplementSum.const 5) h1,
    fun a Ω _ P O v => exists_congr fun x => h2 a Ω P O fun i => Nat.casesOn i x v⟩

theorem ex_fin {n : ℕ} {R : A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → (Fin n → Ω) → (ℕ → Ω) → Prop}
    (h : IsComputablyDefinable fun a Ω _ P O v => R a Ω P O (fun i => v i) fun i => v (i + n)) :
    IsComputablyDefinable fun a Ω _ P O v => ∃ x, R a Ω P O x v := by
  induction n with
  | zero =>
    exact h.of_iff fun _ _ _ _ _ _ =>
      ⟨fun k => ⟨_, k⟩, fun ⟨x, k⟩ => by rwa [Subsingleton.elim (fun _ => _) x]⟩
  | succ n ih =>
    refine (ih (R := fun a Ω _ P O y v => ∃ x, R a Ω P O (Fin.cons x y) v)
      (ex (h.of_iff fun a Ω _ P O v => ?_))).of_iff fun _ _ _ _ _ _ =>
        ⟨fun ⟨_, _, k⟩ => ⟨_, k⟩, fun ⟨x, k⟩ => ⟨Fin.tail x, x 0, by rwa [Fin.cons_self_tail]⟩⟩
    rw [← Fin.cons_self_tail fun i : Fin (n + 1) => v i]
    rfl

theorem forall_lt2 {R : A → FormulaFamily ℕ} {n : A → ℕ} (hn : Computable n)
    (h : IsComputablyDefinable fun (x : A × ℕ) Ω _ P O v => R x.1 x.2 Ω P O v) :
    IsComputablyDefinable fun a Ω _ P O v => ∀ b < n a, R a b Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  simp only [← List.mem_range]
  refine ⟨fun a => (List.range (n a)).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (tailComplementSum.foldr (tailComplementSum.computable_list_range4 hn) (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).centeredMatrixOfCode s))
      (s := fun _ => (ValuedFieldFormula.eq (.nat 0) (.nat 0)).centeredMatrixOfCode)
      (tailComplementSum.computable_natPair (Computable.const 4) (tailComplementSum.computable_natPair
        (hφ.comp (Computable.fst.pair (tailComplementSum.toPaired Computable.snd))) (tailComplementSum.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ P O v => ?_⟩
  · beta_reduce
    induction List.range (n a) with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction List.range (n a) with
    | nil => simp [ValuedFieldFormula.realize3]
    | cons b l ih => rw [List.forall_mem_cons, ih]; exact and_congr_left' (h (a, b) Ω P O v)

theorem exists_lt2 {R : A → FormulaFamily ℕ} {n : A → ℕ} (hn : Computable n)
    (h : IsComputablyDefinable fun (x : A × ℕ) Ω _ P O v => R x.1 x.2 Ω P O v) :
    IsComputablyDefinable fun a Ω _ P O v => ∃ b < n a, R a b Ω P O v :=
  (forall_lt2 (R := fun a b Ω _ P O v => ¬ R a b Ω P O v) hn h.negation).negation.of_iff (by simp)

theorem forall_finite3 {I : Type} [Finite I] {R : I → FormulaFamily A} (h : ∀ i, IsComputablyDefinable (R i)) :
    IsComputablyDefinable fun a Ω _ P O v => ∀ i, R i a Ω P O v := by
  classical
  have := Fintype.ofFinite I
  suffices ∀ s : Finset I, IsComputablyDefinable fun a Ω _ P O v => ∀ i ∈ s, R i a Ω P O v from
    (this Finset.univ).of_iff (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact (eq IsComputableTerm.zero29 IsComputableTerm.zero29).of_iff (by simp)
  | insert i s _ ih => exact ((h i).conj2 ih).of_iff (by simp)

end IsComputablyDefinable

macro "show_function_computable" : tactic => `(tactic| repeat' (first
  | ((with_reducible show Computable _); first | with_reducible exact Computable.const _ | fun_prop)
  | ((try dsimp only); with_reducible_and_instances first
    | refine IsComputableTerm.coord3 ?_
    | refine IsComputableTerm.mul ?_ ?_
    | refine IsComputableTerm.add ?_ ?_
    | refine IsComputableTerm.pow ?_ ?_
    | refine IsComputableTerm.isBetweenAt_of_affine ?_ ?_
    | refine IsComputableTerm.neg2 ?_
    | refine IsComputableTerm.inv2 ?_
    | exact IsComputableTerm.zero29
    | exact IsComputableTerm.one2
    | refine IsComputableTerm.exists_aux_bound_of_ack_estimates ?_
    | refine IsComputableTerm.sum_range3 ?_ ?_
    | refine IsComputableTerm.fintype_sum2 fun _ => ?_
    | refine IsComputablyDefinable.conj2 ?_ ?_
    | refine IsComputablyDefinable.or2 ?_ ?_
    | refine IsComputablyDefinable.negation ?_
    | refine IsComputablyDefinable.eq ?_ ?_
    | refine IsComputablyDefinable.base_proof ?_
    | refine IsComputablyDefinable.int ?_
    | refine IsComputablyDefinable.ex ?_
    | refine IsComputablyDefinable.ex_fin ?_
    | refine IsComputablyDefinable.imp4 ?_ ?_
    | refine IsComputablyDefinable.forall_lt2 ?_ ?_
    | refine IsComputablyDefinable.exists_lt2 ?_ ?_
    | refine IsComputablyDefinable.forall_finite3 fun _ => ?_)))

def AxiomInstance (a : ℕ × ℕ) (Ω : Type) [Field Ω] (P O : Set Ω) (v : ℕ → Ω) : Prop :=
  (∃ x, x ^ (a.2 + 1) + ∑ i ∈ Finset.range (a.2 + 1), v i * x ^ i = 0) ∧
  (v 0 ∈ P → v 1 ∈ P → v 0 + v 1 ∈ P ∧ v 0 * v 1 ∈ P ∧ -v 0 ∈ P ∧ (v 0)⁻¹ ∈ P ∧
    (v 0 ∈ O ∨ (v 0)⁻¹ ∈ O)) ∧
  (v 0 ∈ O → v 1 ∈ O → v 0 + v 1 ∈ O ∧ v 0 * v 1 ∈ O ∧ -v 0 ∈ O ∧ v 0 ∈ P) ∧
  (1 ∈ O ∧ ((a.2 + 1 : ℕ) : Ω) ≠ 0 ∧ (a.1 : Ω)⁻¹ ∉ O) ∧
  (v 0 ∈ O → ∃ b < a.1, ∃ y ∈ O, v 0 = (b : Ω) + a.1 * y) ∧
  (v 0 ∈ P → ∃ i < a.2 + 1, ∃ y ∈ P, ∃ u ∈ O, (u ≠ 0 ∧ u⁻¹ ∈ O) ∧
    v 0 = u * ((a.1 : Ω) ^ i * y ^ (a.2 + 1))) ∧
  ((∀ i < a.2 + 2, v i ∈ O) → ¬ (v 0 ≠ 0 ∧ (v 0)⁻¹ ∈ O) → (v 1 ≠ 0 ∧ (v 1)⁻¹ ∈ O) →
    ∃ b ∈ P, ¬ (b ≠ 0 ∧ b⁻¹ ∈ O) ∧ ∑ i ∈ Finset.range (a.2 + 2), v i * b ^ i = 0)

theorem axiom_scheme_definable : IsComputablyDefinable AxiomInstance := by
  unfold AxiomInstance
  show_function_computable

end Computable2.FirstOrder2
