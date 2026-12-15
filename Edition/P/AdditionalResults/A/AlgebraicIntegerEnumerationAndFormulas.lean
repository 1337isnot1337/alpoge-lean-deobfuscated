/- Reading edition
Builds a computable surjective enumeration of algebraic integers and proves closure lemmas
for coded terms and formulas, including reindexing variables and existential or universal
quantification over variable lists.
-/

import P.AdditionalResults.S.SemicomputableWitnessesAndDefinability

set_option linter.unusedSectionVars false

namespace Computable2

open Computable2.K MvPolynomial

variable [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] {R : Type} [CommRing R] [Algebra R AlgNumbers] [ComputablyEnumerable R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

open Classical in
noncomputable def integerOfCode (x : AlgNumbers × List ℤ) : AlgebraicIntegers :=
  if h : IsIntegral ℤ x.1 ∧ x.1 ^ x.2.length + ComputableAlg.ev (x.2.map fun n : ℤ => (n : AlgNumbers)) x.1 = 0 then
    ⟨x.1, h.1⟩ else 0

theorem decodeIntegral_surjective : Function.Surjective integerOfCode := by
  rintro ⟨z, g, hg, hz⟩
  have e : ComputableAlg.polyOfList ((List.range g.natDegree).map g.coeff) + Polynomial.X ^ g.natDegree = g := by
    ext i
    rw [Polynomial.coeff_add, ComputableAlg.coeff_polyOfList, Polynomial.coeff_X_pow]
    rcases lt_trichotomy i g.natDegree with h | rfl | h
    · simp [h, h.ne]
    · simp [hg.coeff_natDegree]
    · simp [h.ne', h.not_gt, Polynomial.coeff_eq_zero_of_natDegree_lt h]
  refine ⟨(z, (List.range g.natDegree).map g.coeff), dif_pos ⟨⟨g, hg, hz⟩, ?_⟩⟩
  rw [← Polynomial.aeval_def, ← e, map_add, ComputableAlg.aeval_polyOfList_eq_ev, map_pow, Polynomial.aeval_X] at hz
  simpa only [List.length_map, List.length_range, add_comm] using hz

theorem computable_decodeIntegral : Computable fun x => algebraMap AlgebraicIntegers AlgNumbers (integerOfCode x) := by
  have t : ComputablePred fun x : AlgNumbers × List ℤ =>
      x.1 ^ x.2.length + ComputableAlg.ev (x.2.map fun n : ℤ => (n : AlgNumbers)) x.1 = 0 := by
    unfold ComputableAlg.ev
    exact tailComplementSum.pred_eq (by fun_prop) (by fun_prop)
  obtain ⟨D, t'⟩ := id t
  refine (tailComplementSum.ite_guard t Computable.fst (Computable.const 0)).of_eq fun x => ?_
  unfold integerOfCode
  split_ifs with h h' h'
  · rfl
  · refine absurd ⟨⟨Polynomial.X ^ x.2.length + ComputableAlg.polyOfList x.2, ?_, ?_⟩, h⟩ h'
    · refine Polynomial.monic_X_pow_add ((Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_)
      rw [ComputableAlg.coeff_polyOfList, List.getD_eq_default _ _ hm]
    · rwa [← Polynomial.aeval_def, map_add, ComputableAlg.aeval_polyOfList_eq_ev, map_pow, Polynomial.aeval_X]
  · exact absurd h'.2 h
  · rfl

noncomputable instance : ComputablyEnumerable AlgebraicIntegers where
  genSeq n := integerOfCode ((Encodable.decode n).getD (0, []))
  surj x := let ⟨y, h⟩ := decodeIntegral_surjective x; ⟨Encodable.encode y, by simpa using h⟩
  comp := computable_decodeIntegral.comp (Computable.option_getD Computable.decode (Computable.const _))
  inj := Subtype.val_injective

variable {F G : A → ∀ i, (ℕ → Ω i) → Ω i} {P Q : A → ∀ i, (ℕ → Ω i) → Prop}

theorem ExplicitRepresentation.coord3 {n : A → ℕ} (h : Computable n) : ExplicitRepresentation e fun a _ v => v (n a) :=
  ⟨fun a => .var (2 * n a), tailComplementSum.computable_natPair (Computable.const 0) (tailComplementSum.mul (Computable.const 2) h),
    fun _ _ _ => by simp [FieldTerm.eval, assignment2]⟩

theorem ExplicitRepresentation.congr7 (h : ExplicitRepresentation e F) (k : ∀ a i v, F a i v = G a i v) : ExplicitRepresentation e G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a i v => (k a i v).symm.trans (h a i v)⟩

theorem ExplicitRepresentation.comp (h : ExplicitRepresentation e F) {g : B → A} (hg : Computable g) : ExplicitRepresentation e fun b i v => F (g b) i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a i v => h _ i v⟩

theorem ExplicitRepresentation.algebraMap_const {c : A → R} (h : Computable fun a => algebraMap R AlgNumbers (c a)) :
    ExplicitRepresentation e fun a i (_ : ℕ → Ω i) => e i (c a) := by
  obtain ⟨k, k₁, k₂⟩ := ComputableAlg.rePred_exists_computable_choice
    (r := fun x : A × ℕ => algebraMap R AlgNumbers (genSeq x.2) = algebraMap R AlgNumbers (c x.1))
    (tailComplementSum.pred_eq (ComputablyEnumerable.comp.comp Computable.snd) (h.comp Computable.fst)).to_re
    fun a => (ComputablyEnumerable.surj (c a)).imp fun _ q => congrArg _ q
  refine ⟨fun a => .var (2 * k a + 1), tailComplementSum.computable_natPair (Computable.const 0)
    (tailComplementSum.add (tailComplementSum.mul (Computable.const 2) k₁) (Computable.const 1)), fun a i v => ?_⟩
  rw [FieldTerm.eval, assignment2, if_neg (by omega), show (2 * k a + 1) / 2 = k a by omega, ComputablyEnumerable.inj (k₂ a)]

theorem ExplicitRepresentation.exists_aux_bound_of_ack_estimates {n : A → ℕ} (h : Computable n) : ExplicitRepresentation e fun a i (_ : ℕ → Ω i) => (n a : Ω i) :=
  ⟨fun a => .nat (n a), tailComplementSum.computable_natPair (Computable.const 1) h, fun _ _ _ => rfl⟩

theorem ExplicitRepresentation.zero28 : ExplicitRepresentation e fun (_ : A) i (_ : ℕ → Ω i) => (0 : Ω i) :=
  (ExplicitRepresentation.exists_aux_bound_of_ack_estimates (Computable.const 0)).congr7 fun _ _ _ => Nat.cast_zero

theorem ExplicitRepresentation.one2 : ExplicitRepresentation e fun (_ : A) i (_ : ℕ → Ω i) => (1 : Ω i) :=
  (ExplicitRepresentation.exists_aux_bound_of_ack_estimates (Computable.const 1)).congr7 fun _ _ _ => Nat.cast_one

theorem ExplicitRepresentation.ofNat3 (n : ℕ) [n.AtLeastTwo] :
    ExplicitRepresentation e fun (_ : A) i (_ : ℕ → Ω i) => (OfNat.ofNat n : Ω i) :=
  (ExplicitRepresentation.exists_aux_bound_of_ack_estimates (Computable.const n)).congr7 fun _ _ _ => Nat.cast_ofNat

theorem ExplicitRepresentation.add (h : ExplicitRepresentation e F) (k : ExplicitRepresentation e G) : ExplicitRepresentation e fun a i v => F a i v + G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .add (t a) (s a), tailComplementSum.computable_natPair (Computable.const 2) (tailComplementSum.computable_natPair ht hs),
    fun a i v => by simp only [h, k, FieldTerm.eval]⟩

theorem ExplicitRepresentation.mul (h : ExplicitRepresentation e F) (k : ExplicitRepresentation e G) : ExplicitRepresentation e fun a i v => F a i v * G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .mul (t a) (s a), tailComplementSum.computable_natPair (Computable.const 3) (tailComplementSum.computable_natPair ht hs),
    fun a i v => by simp only [h, k, FieldTerm.eval]⟩

theorem ExplicitRepresentation.neg2 (h : ExplicitRepresentation e F) : ExplicitRepresentation e fun a i v => -F a i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), tailComplementSum.computable_natPair (Computable.const 4) ht,
    fun a i v => by simp only [h, FieldTerm.eval]⟩

theorem ExplicitRepresentation.inv2 (h : ExplicitRepresentation e F) : ExplicitRepresentation e fun a i v => (F a i v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), tailComplementSum.computable_natPair (Computable.const 5) ht,
    fun a i v => by simp only [h, FieldTerm.eval]⟩

theorem ExplicitRepresentation.sub2 (h : ExplicitRepresentation e F) (k : ExplicitRepresentation e G) : ExplicitRepresentation e fun a i v => F a i v - G a i v :=
  (h.add k.neg2).congr7 fun _ _ _ => (sub_eq_add_neg _ _).symm

theorem ExplicitRepresentation.isBetweenAt_of_affine (h : ExplicitRepresentation e F) (k : ExplicitRepresentation e G) : ExplicitRepresentation e fun a i v => F a i v / G a i v :=
  (h.mul k.inv2).congr7 fun _ _ _ => (div_eq_mul_inv _ _).symm

theorem ExplicitRepresentation.int {n : A → ℤ} (h : Computable n) : ExplicitRepresentation e fun a i (_ : ℕ → Ω i) => (n a : Ω i) :=
  ((ExplicitRepresentation.exists_aux_bound_of_ack_estimates (tailComplementSum.computable_toNat h)).sub2 (ExplicitRepresentation.exists_aux_bound_of_ack_estimates (tailComplementSum.computable_toNat (tailComplementSum.computable_int_neg2 h)))).congr7 fun a i _ => by
    have := congrArg (Int.cast : ℤ → Ω i) (Int.toNat_sub_toNat_neg (n a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

theorem ExplicitRepresentation.ite_guard {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : ExplicitRepresentation e F) (k : ExplicitRepresentation e G) :
    ExplicitRepresentation e fun a i v => if q a then F a i v else G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => if q a then t a else s a, (tailComplementSum.ite_guard hq ht hs).of_eq fun a => by
    beta_reduce; split_ifs <;> rfl,
    fun a i v => by beta_reduce; split_ifs <;> simp only [h, k]⟩

theorem ExplicitRepresentation.list_sum {F : A × B → ∀ i, (ℕ → Ω i) → Ω i} (h : ExplicitRepresentation e F) {l : A → List B}
    (hl : Computable l) : ExplicitRepresentation e fun a i v => ((l a).map fun b => F (a, b) i v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (tailComplementSum.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).centeredMatrixOfCode s))
      (s := fun _ => (FieldTerm.nat 0).centeredMatrixOfCode)
      (tailComplementSum.computable_natPair (Computable.const 2) (tailComplementSum.computable_natPair
        (ht.comp (Computable.fst.pair (tailComplementSum.toPaired Computable.snd))) (tailComplementSum.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [FieldTerm.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem ExplicitRepresentation.list_prod2 {F : A × B → ∀ i, (ℕ → Ω i) → Ω i} (h : ExplicitRepresentation e F) {l : A → List B}
    (hl : Computable l) : ExplicitRepresentation e fun a i v => ((l a).map fun b => F (a, b) i v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (tailComplementSum.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).centeredMatrixOfCode s))
      (s := fun _ => (FieldTerm.nat 1).centeredMatrixOfCode)
      (tailComplementSum.computable_natPair (Computable.const 3) (tailComplementSum.computable_natPair
        (ht.comp (Computable.fst.pair (tailComplementSum.toPaired Computable.snd))) (tailComplementSum.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [FieldTerm.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem ExplicitRepresentation.pow (h : ExplicitRepresentation e F) {n : A → ℕ} (hn : Computable n) : ExplicitRepresentation e fun a i v => F a i v ^ n a :=
  (ExplicitRepresentation.list_prod2 (h.comp (Computable.fst (β := ℕ))) (tailComplementSum.computable_list_range4 hn)).congr7 fun _ _ _ => by simp

theorem ExplicitRepresentation.range_sum {F : A × ℕ → ∀ i, (ℕ → Ω i) → Ω i} (h : ExplicitRepresentation e F) {n : A → ℕ}
    (hn : Computable n) : ExplicitRepresentation e fun a i v => ∑ k ∈ Finset.range (n a), F (a, k) i v :=
  (ExplicitRepresentation.list_sum h (tailComplementSum.computable_list_range4 hn)).congr7 fun _ _ _ => rfl

theorem ExplicitRepresentation.range_prod {F : A × ℕ → ∀ i, (ℕ → Ω i) → Ω i} (h : ExplicitRepresentation e F) {n : A → ℕ}
    (hn : Computable n) : ExplicitRepresentation e fun a i v => ∏ k ∈ Finset.range (n a), F (a, k) i v :=
  (ExplicitRepresentation.list_prod2 h (tailComplementSum.computable_list_range4 hn)).congr7 fun _ _ _ => rfl

theorem ExplicitRepresentation.fintype_sum [Fintype κ] {F : κ → A → ∀ i, (ℕ → Ω i) → Ω i} (h : ∀ k, ExplicitRepresentation e (F k)) :
    ExplicitRepresentation e fun a i v => ∑ k, F k a i v := by
  suffices ∀ s : Finset κ, ExplicitRepresentation e fun a i v => ∑ k ∈ s, F k a i v from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact ExplicitRepresentation.zero28
  | cons k s hk ih => exact ((h k).add ih).congr7 fun _ _ _ => by rw [Finset.sum_cons]

theorem ExplicitRepresentation.fintype_prod2 [Fintype κ] {F : κ → A → ∀ i, (ℕ → Ω i) → Ω i} (h : ∀ k, ExplicitRepresentation e (F k)) :
    ExplicitRepresentation e fun a i v => ∏ k, F k a i v := by
  suffices ∀ s : Finset κ, ExplicitRepresentation e fun a i v => ∏ k ∈ s, F k a i v from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact ExplicitRepresentation.one2
  | cons k s hk ih => exact ((h k).mul ih).congr7 fun _ _ _ => by rw [Finset.prod_cons]

theorem ExplicitRepresentation.eq (h : ExplicitRepresentation e F) (k : ExplicitRepresentation e G) : IsFormulaDefinable e fun a i v => F a i v = G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .eq (t a) (s a), tailComplementSum.computable_natPair (Computable.const 0) (tailComplementSum.computable_natPair ht hs),
    fun a i v => by simp only [h, k, ValuedFieldFormula.realize3]⟩

theorem IsFormulaDefinable.congr (h : IsFormulaDefinable e P) (k : ∀ a i v, P a i v ↔ Q a i v) : IsFormulaDefinable e Q := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a i v => (k a i v).symm.trans (h a i v)⟩

theorem IsFormulaDefinable.comp (h : IsFormulaDefinable e P) {g : B → A} (hg : Computable g) : IsFormulaDefinable e fun b i v => P (g b) i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a i v => h _ i v⟩

theorem IsFormulaDefinable.of_computablePred {q : A → Prop} (hq : ComputablePred q) : IsFormulaDefinable e fun a i (_ : ℕ → Ω i) => q a := by
  obtain ⟨D, -⟩ := id hq
  exact ((ExplicitRepresentation.ite_guard hq ExplicitRepresentation.zero28 ExplicitRepresentation.one2).eq ExplicitRepresentation.zero28).congr fun a i v => by
    split_ifs with h <;> simp [h]

theorem IsFormulaDefinable.const5 (q : Prop) [Decidable q] : IsFormulaDefinable e fun (_ : A) i (_ : ℕ → Ω i) => q := by
  rename_i D
  cases D with
  | isTrue h => exact (ExplicitRepresentation.zero28.eq ExplicitRepresentation.zero28).congr fun _ _ _ => by simp [h]
  | isFalse h => exact (ExplicitRepresentation.one2.eq ExplicitRepresentation.zero28).congr fun _ _ _ => by simp [h]

theorem IsFormulaDefinable.negation (h : IsFormulaDefinable e P) : IsFormulaDefinable e fun a i v => ¬ P a i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .not (t a), tailComplementSum.computable_natPair (Computable.const 3) ht,
    fun a i v => by simp only [h, ValuedFieldFormula.realize3]⟩

theorem IsFormulaDefinable.conj2 (h : IsFormulaDefinable e P) (k : IsFormulaDefinable e Q) : IsFormulaDefinable e fun a i v => P a i v ∧ Q a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .and (t a) (s a), tailComplementSum.computable_natPair (Computable.const 4) (tailComplementSum.computable_natPair ht hs),
    fun a i v => by simp only [h, k, ValuedFieldFormula.realize3]⟩

theorem IsFormulaDefinable.disjunction (h : IsFormulaDefinable e P) (k : IsFormulaDefinable e Q) : IsFormulaDefinable e fun a i v => P a i v ∨ Q a i v :=
  (h.negation.conj2 k.negation).negation.congr fun _ _ _ => by tauto

theorem IsFormulaDefinable.imp_of_const (h : IsFormulaDefinable e P) (k : IsFormulaDefinable e Q) : IsFormulaDefinable e fun a i v => P a i v → Q a i v :=
  (h.conj2 k.negation).negation.congr fun _ _ _ => by tauto

theorem IsFormulaDefinable.iff (h : IsFormulaDefinable e P) (k : IsFormulaDefinable e Q) : IsFormulaDefinable e fun a i v => P a i v ↔ Q a i v :=
  ((h.imp_of_const k).conj2 (k.imp_of_const h)).congr fun _ _ _ => by tauto

theorem IsFormulaDefinable.forall_mem_list2 {P : A × B → ∀ i, (ℕ → Ω i) → Prop} (h : IsFormulaDefinable e P) {l : A → List B}
    (hl : Computable l) : IsFormulaDefinable e fun a i v => ∀ b ∈ l a, P (a, b) i v := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (t (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (tailComplementSum.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (t (a, b)).centeredMatrixOfCode s))
      (s := fun _ => (ValuedFieldFormula.eq (.nat 0) (.nat 0)).centeredMatrixOfCode)
      (tailComplementSum.computable_natPair (Computable.const 4) (tailComplementSum.computable_natPair
        (ht.comp (Computable.fst.pair (tailComplementSum.toPaired Computable.snd))) (tailComplementSum.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [ValuedFieldFormula.realize3]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem IsFormulaDefinable.exists_mem_list2 {P : A × B → ∀ i, (ℕ → Ω i) → Prop} (h : IsFormulaDefinable e P) {l : A → List B}
    (hl : Computable l) : IsFormulaDefinable e fun a i v => ∃ b ∈ l a, P (a, b) i v :=
  (h.negation.forall_mem_list2 hl).negation.congr fun _ _ _ => by simp

theorem IsFormulaDefinable.forall_lt2 {P : A × ℕ → ∀ i, (ℕ → Ω i) → Prop} (h : IsFormulaDefinable e P) {n : A → ℕ}
    (hn : Computable n) : IsFormulaDefinable e fun a i v => ∀ k < n a, P (a, k) i v :=
  (h.forall_mem_list2 (tailComplementSum.computable_list_range4 hn)).congr fun _ _ _ => by simp

theorem IsFormulaDefinable.exists_lt2 {P : A × ℕ → ∀ i, (ℕ → Ω i) → Prop} (h : IsFormulaDefinable e P) {n : A → ℕ}
    (hn : Computable n) : IsFormulaDefinable e fun a i v => ∃ k < n a, P (a, k) i v :=
  (h.exists_mem_list2 (tailComplementSum.computable_list_range4 hn)).congr fun _ _ _ => by simp

theorem IsFormulaDefinable.forall_finite [Finite κ] {P : κ → A → ∀ i, (ℕ → Ω i) → Prop} (h : ∀ k, IsFormulaDefinable e (P k)) :
    IsFormulaDefinable e fun a i v => ∀ k, P k a i v := by
  have := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, IsFormulaDefinable e fun a i v => ∀ k ∈ s, P k a i v from
    (this Finset.univ).congr fun _ _ _ => by simp
  intro s
  induction s using Finset.cons_induction with
  | empty => exact (ExplicitRepresentation.zero28.eq ExplicitRepresentation.zero28).congr fun _ _ _ => by simp
  | cons k s _ ih => exact ((h k).conj2 ih).congr fun _ _ _ => by simp

theorem IsFormulaDefinable.exists_finite [Finite κ] {P : κ → A → ∀ i, (ℕ → Ω i) → Prop} (h : ∀ k, IsFormulaDefinable e (P k)) :
    IsFormulaDefinable e fun a i v => ∃ k, P k a i v :=
  (IsFormulaDefinable.forall_finite fun k => (h k).negation).negation.congr fun _ _ _ => by simp

omit [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] in
theorem exists_reindexed_formula {φ : A → ValuedFieldFormula} (hφ : Computable fun a => (φ a).centeredMatrixOfCode) {g : A × ℕ → ℕ}
    (hg : Computable g) : ∃ ψ : A → ValuedFieldFormula, Computable (fun a => (ψ a).centeredMatrixOfCode) ∧
      ∀ a {K : Type} [Field K] (w : ℕ → K),
        (ψ a).realize3 ∅ ∅ w ↔ (φ a).realize3 ∅ ∅ fun j => w (g (a, j)) :=
  ⟨fun a => .reindex2 ((List.range ((φ a).centeredMatrixOfCode + 1)).map fun j => g (a, j)) (φ a),
    tailComplementSum.computable_natPair (Computable.const 6) (tailComplementSum.computable_natPair (tailComplementSum.computable_encode
      (tailComplementSum.map (tailComplementSum.computable_list_range4 (tailComplementSum.computable_succ hφ)) (h := fun a j => g (a, j)) hg)) hφ),
    fun a _ _ w => by
      simp only [ValuedFieldFormula.realize3]
      exact Completeness2.formula_eval_congr_le_code _ fun j hj => by simp [Nat.lt_succ_of_le hj]⟩

omit [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] in
theorem iterate_ex_realize_iff {K : Type} [Field K] (n : ℕ) (φ : ValuedFieldFormula) (v : ℕ → K) :
    (ValuedFieldFormula.ex^[n] φ).realize3 ∅ ∅ v ↔ ∃ w : List K, w.length = n ∧ φ.realize3 ∅ ∅ (extendSeqByList w v) := by
  induction n generalizing φ with
  | zero => simp [prepend_nil]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [prepend_cons]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [prepend_cons] at hx⟩

theorem IsFormulaDefinable.base_proof {e : ∀ i, AlgNumbers →+* Ω i} (h : IsFormulaDefinable (fun i => (e i).comp (algebraMap R AlgNumbers)) P) : IsFormulaDefinable e P := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := exists_reindexed_formula hφ (g := fun x => if x.2 % 2 = 0 then x.2 else
      2 * Encodable.encode (algebraMap R AlgNumbers (genSeq (x.2 / 2))) + 1)
    (tailComplementSum.ite_guard (tailComplementSum.pred_eq (by fun_prop) (by fun_prop)) Computable.snd (tailComplementSum.add (tailComplementSum.mul (Computable.const 2)
      (tailComplementSum.computable_encode (ComputablyEnumerable.comp.comp (by fun_prop)))) (Computable.const 1)))
  refine ⟨ψ, h₁, fun a i v => ?_⟩
  rw [h, h₂]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  by_cases c : j % 2 = 0
  · simp only [assignment2, c, if_true]
  · simp only [assignment2, c, if_false]
    rw [if_neg (by omega), Nat.mul_add_div two_pos]
    simp [genSeq]

theorem IsFormulaDefinable.pull {J : Type 1} (h : IsFormulaDefinable e P) (s : J → I) :
    IsFormulaDefinable (Ω := fun j => Ω (s j)) (fun j => e (s j)) fun a j v => P a (s j) v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a j v => h a (s j) v⟩

theorem IsFormulaDefinable.reindex2 (h : IsFormulaDefinable e P) {g : A × ℕ → ℕ} (hg : Computable g) :
    IsFormulaDefinable e fun a i v => P a i fun k => v (g (a, k)) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := exists_reindexed_formula hφ
    (g := fun x => if x.2 % 2 = 0 then 2 * g (x.1, x.2 / 2) else x.2)
    (tailComplementSum.ite_guard (tailComplementSum.pred_eq (by fun_prop) (by fun_prop))
      (tailComplementSum.mul (Computable.const 2) (hg.comp (by fun_prop))) Computable.snd)
  refine ⟨ψ, h₁, fun a i v => ?_⟩
  beta_reduce
  rw [h, h₂]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  by_cases c : j % 2 = 0 <;> simp [assignment2, c]

theorem IsFormulaDefinable.exists_list (h : IsFormulaDefinable e P) {n : A → ℕ} (hn : Computable n) :
    IsFormulaDefinable e fun a i v => ∃ w : List (Ω i), w.length = n a ∧ P a i (extendSeqByList w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := exists_reindexed_formula hφ (g := fun x => if x.2 % 2 = 0 then
      if x.2 / 2 < n x.1 then x.2 / 2 else n x.1 + 2 * (x.2 / 2 - n x.1) else n x.1 + x.2)
    (tailComplementSum.ite_guard (tailComplementSum.pred_eq (by fun_prop) (by fun_prop))
      (tailComplementSum.ite_guard (tailComplementSum.pred_nat_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)) (by fun_prop))
  refine ⟨fun a => ValuedFieldFormula.ex^[n a] (ψ a), (tailComplementSum.iterate (h := fun _ c => Nat.pair 5 c)
    (tailComplementSum.computable_natPair (Computable.const 5) Computable.snd) hn h₁).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction n a with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, ValuedFieldFormula.centeredMatrixOfCode]
  · beta_reduce
    rw [iterate_ex_realize_iff]
    refine exists_congr fun w => and_congr_right fun hw => ?_
    rw [h, h₂]
    refine iff_of_eq (congrArg _ (funext fun j => ?_))
    by_cases c : j % 2 = 0
    · by_cases d : j / 2 < n a
      · simp only [c, d, if_true]
        rw [assignment2, if_pos c, prepend_lt_length _ (hw ▸ d), prepend_lt_length _ (hw ▸ d)]
      · simp only [c, d, if_true, if_false]
        rw [prepend_length_add hw, assignment2, if_pos c, assignment2, if_pos (by omega), Nat.mul_div_cancel_left _ two_pos,
          ← prepend_length_add hw v, Nat.add_sub_cancel' (not_lt.1 d)]
    · simp only [c, if_false]
      rw [prepend_length_add hw, assignment2, if_neg c, assignment2, if_neg c]

theorem IsFormulaDefinable.forall_list (h : IsFormulaDefinable e P) {n : A → ℕ} (hn : Computable n) :
    IsFormulaDefinable e fun a i v => ∀ w : List (Ω i), w.length = n a → P a i (extendSeqByList w v) :=
  (h.negation.exists_list hn).negation.congr fun _ _ _ => by simp

end Computable2
