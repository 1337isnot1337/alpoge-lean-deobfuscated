/- Reading edition
Develops computably coded terms over algebraic closures of ℚₚ, proving closure under
arithmetic and finite sums or products, and that equality, membership in ℚₚ, and
membership in ℤₚ are definable.
-/

import P.AdditionalResults.C.ComputableAlgebraicNumbersAndPadicFormulas

namespace Computable2

abbrev PadicPredicate2 (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop

abbrev PadicTermFamily (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → PadicAlgCl p

theorem FieldTerm.eq_of_encode_eq : ∀ {a b : FieldTerm}, a.centeredMatrixOfCode = b.centeredMatrixOfCode → a = b := by
  intro a
  induction a with
  | var i => intro b h; cases b <;> simp_all [FieldTerm.centeredMatrixOfCode]
  | nat i => intro b h; cases b <;> simp_all [FieldTerm.centeredMatrixOfCode]
  | add a a' ih ih' =>
    intro b h; cases b <;> simp [FieldTerm.centeredMatrixOfCode] at h
    rw [ih h.1, ih' h.2]
  | mul a a' ih ih' =>
    intro b h; cases b <;> simp [FieldTerm.centeredMatrixOfCode] at h
    rw [ih h.1, ih' h.2]
  | neg a ih =>
    intro b h; cases b <;> simp [FieldTerm.centeredMatrixOfCode] at h
    rw [ih h]
  | inv a ih =>
    intro b h; cases b <;> simp [FieldTerm.centeredMatrixOfCode] at h
    rw [ih h]

theorem ValuedFieldFormula.eq_of_encode_eq : ∀ {a b : ValuedFieldFormula}, a.centeredMatrixOfCode = b.centeredMatrixOfCode → a = b := by
  intro a
  induction a with
  | eq a a' =>
    intro b h; cases b <;> simp [ValuedFieldFormula.centeredMatrixOfCode] at h
    rw [FieldTerm.eq_of_encode_eq h.1, FieldTerm.eq_of_encode_eq h.2]
  | base a =>
    intro b h; cases b <;> simp [ValuedFieldFormula.centeredMatrixOfCode] at h
    rw [FieldTerm.eq_of_encode_eq h]
  | int a =>
    intro b h; cases b <;> simp [ValuedFieldFormula.centeredMatrixOfCode] at h
    rw [FieldTerm.eq_of_encode_eq h]
  | not a ih =>
    intro b h; cases b <;> simp [ValuedFieldFormula.centeredMatrixOfCode] at h
    rw [ih h]
  | and a a' ih ih' =>
    intro b h; cases b <;> simp [ValuedFieldFormula.centeredMatrixOfCode] at h
    rw [ih h.1, ih' h.2]
  | ex a ih =>
    intro b h; cases b <;> simp [ValuedFieldFormula.centeredMatrixOfCode] at h
    rw [ih h]
  | reindex2 l a ih =>
    intro b h; cases b <;> simp [ValuedFieldFormula.centeredMatrixOfCode] at h
    rw [h.1, ih h.2]

variable {A B : Type} [Primcodable A] [Primcodable B]

def IsPadicTermComputable (F : PadicTermFamily A) : Prop :=
  ∃ t : A → FieldTerm, Computable (fun a => (t a).centeredMatrixOfCode) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), F a p v = (t a).eval v

namespace IsPadicTermComputable

variable {F G : PadicTermFamily A}

theorem congr7 (h : IsPadicTermComputable F) (e : ∀ a p [Fact p.Prime] v, F a p v = G a p v) : IsPadicTermComputable G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem comp (h : IsPadicTermComputable F) {g : B → A} (hg : Computable g) : IsPadicTermComputable fun b p _ v => F (g b) p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a p _ v => h _ p v⟩

theorem coord3 {i : A → ℕ} (hi : Computable i) : IsPadicTermComputable fun a _ _ v => v (i a) :=
  ⟨fun a => .var (i a), tailComplementSum.computable_natPair (Computable.const 0) hi, fun _ _ _ _ => rfl⟩

theorem exists_aux_bound_of_ack_estimates {i : A → ℕ} (hi : Computable i) : IsPadicTermComputable fun a p _ _ => (i a : PadicAlgCl p) :=
  ⟨fun a => .nat (i a), tailComplementSum.computable_natPair (Computable.const 1) hi, fun _ _ _ _ => rfl⟩

theorem add (h : IsPadicTermComputable F) (h' : IsPadicTermComputable G) : IsPadicTermComputable fun a p _ v => F a p v + G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .add (t a) (s a), tailComplementSum.computable_natPair (Computable.const 2) (tailComplementSum.computable_natPair ht hs),
    fun a p _ v => by simp only [h, h', FieldTerm.eval]⟩

theorem mul (h : IsPadicTermComputable F) (h' : IsPadicTermComputable G) : IsPadicTermComputable fun a p _ v => F a p v * G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), tailComplementSum.computable_natPair (Computable.const 3) (tailComplementSum.computable_natPair ht hs),
    fun a p _ v => by simp only [h, h', FieldTerm.eval]⟩

theorem neg2 (h : IsPadicTermComputable F) : IsPadicTermComputable fun a p _ v => -F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), tailComplementSum.computable_natPair (Computable.const 4) ht,
    fun a p _ v => by simp only [h, FieldTerm.eval]⟩

theorem inv2 (h : IsPadicTermComputable F) : IsPadicTermComputable fun a p _ v => (F a p v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), tailComplementSum.computable_natPair (Computable.const 5) ht,
    fun a p _ v => by simp only [h, FieldTerm.eval]⟩

theorem sub2 (h : IsPadicTermComputable F) (h' : IsPadicTermComputable G) : IsPadicTermComputable fun a p _ v => F a p v - G a p v :=
  (h.add h'.neg2).congr7 fun _ _ _ _ => (sub_eq_add_neg _ _).symm

theorem isBetweenAt_of_affine (h : IsPadicTermComputable F) (h' : IsPadicTermComputable G) : IsPadicTermComputable fun a p _ v => F a p v / G a p v :=
  (h.mul h'.inv2).congr7 fun _ _ _ _ => (div_eq_mul_inv _ _).symm

theorem zero28 : IsPadicTermComputable fun (_ : A) p _ _ => (0 : PadicAlgCl p) :=
  (exists_aux_bound_of_ack_estimates (Computable.const 0)).congr7 fun _ _ _ _ => Nat.cast_zero

theorem one2 : IsPadicTermComputable fun (_ : A) p _ _ => (1 : PadicAlgCl p) :=
  (exists_aux_bound_of_ack_estimates (Computable.const 1)).congr7 fun _ _ _ _ => Nat.cast_one

theorem ofNat3 (n : ℕ) [n.AtLeastTwo] : IsPadicTermComputable fun (_ : A) p _ _ => (OfNat.ofNat n : PadicAlgCl p) :=
  exists_aux_bound_of_ack_estimates (Computable.const n)

theorem int {i : A → ℤ} (hi : Computable i) : IsPadicTermComputable fun a p _ _ => (i a : PadicAlgCl p) :=
  ((exists_aux_bound_of_ack_estimates (tailComplementSum.computable_toNat hi)).sub2 (exists_aux_bound_of_ack_estimates (tailComplementSum.computable_toNat (tailComplementSum.computable_int_neg2 hi)))).congr7 fun a p _ _ => by
    have := congrArg (Int.cast : ℤ → PadicAlgCl p) (Int.toNat_sub_toNat_neg (i a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

theorem ite_guard {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : IsPadicTermComputable F) (h' : IsPadicTermComputable G) :
    IsPadicTermComputable fun a p _ v => if q a then F a p v else G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => if q a then t a else s a, (tailComplementSum.ite_guard hq ht hs).of_eq fun a => by
    beta_reduce; split_ifs <;> rfl,
    fun a p _ v => by beta_reduce; split_ifs <;> simp only [h, h']⟩

theorem list_sum {F : PadicTermFamily (A × B)} (h : IsPadicTermComputable F) {l : A → List B} (hl : Computable l) :
    IsPadicTermComputable fun a p _ v => ((l a).map fun b => F (a, b) p v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (tailComplementSum.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).centeredMatrixOfCode s))
      (s := fun _ => (FieldTerm.nat 0).centeredMatrixOfCode)
      (tailComplementSum.computable_natPair (Computable.const 2) (tailComplementSum.computable_natPair
        (ht.comp (Computable.fst.pair (tailComplementSum.toPaired Computable.snd))) (tailComplementSum.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [FieldTerm.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem list_prod2 {F : PadicTermFamily (A × B)} (h : IsPadicTermComputable F) {l : A → List B} (hl : Computable l) :
    IsPadicTermComputable fun a p _ v => ((l a).map fun b => F (a, b) p v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (tailComplementSum.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).centeredMatrixOfCode s))
      (s := fun _ => (FieldTerm.nat 1).centeredMatrixOfCode)
      (tailComplementSum.computable_natPair (Computable.const 3) (tailComplementSum.computable_natPair
        (ht.comp (Computable.fst.pair (tailComplementSum.toPaired Computable.snd))) (tailComplementSum.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [FieldTerm.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem pow (h : IsPadicTermComputable F) {n : A → ℕ} (hn : Computable n) : IsPadicTermComputable fun a p _ v => F a p v ^ n a :=
  (list_prod2 (h.comp (Computable.fst (β := ℕ))) (tailComplementSum.computable_list_range4 hn)).congr7 fun _ _ _ _ => by simp

theorem range_sum {F : PadicTermFamily (A × ℕ)} (h : IsPadicTermComputable F) {n : A → ℕ} (hn : Computable n) :
    IsPadicTermComputable fun a p _ v => ∑ i ∈ Finset.range (n a), F (a, i) p v :=
  (list_sum h (tailComplementSum.computable_list_range4 hn)).congr7 fun _ _ _ _ => rfl

theorem fintype_sum {ι : Type} [Fintype ι] {F : ι → PadicTermFamily A} (h : ∀ i, IsPadicTermComputable (F i)) :
    IsPadicTermComputable fun a p _ v => ∑ i, F i a p v := by
  classical
  suffices ∀ s : Finset ι, IsPadicTermComputable fun a p _ v => ∑ i ∈ s, F i a p v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact zero28
  | insert i s hi ih => exact ((h i).add ih).congr7 fun _ _ _ _ => (Finset.sum_insert hi).symm

theorem fintype_prod2 {ι : Type} [Fintype ι] {F : ι → PadicTermFamily A} (h : ∀ i, IsPadicTermComputable (F i)) :
    IsPadicTermComputable fun a p _ v => ∏ i, F i a p v := by
  classical
  suffices ∀ s : Finset ι, IsPadicTermComputable fun a p _ v => ∏ i ∈ s, F i a p v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact one2
  | insert i s hi ih => exact ((h i).mul ih).congr7 fun _ _ _ _ => (Finset.prod_insert hi).symm

theorem eq (h : IsPadicTermComputable F) (h' : IsPadicTermComputable G) : IsPadicDefinable fun a p _ v => F a p v = G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), tailComplementSum.computable_natPair (Computable.const 0) (tailComplementSum.computable_natPair ht hs),
    fun a p _ v => by simp only [h, h', ValuedFieldFormula.realizePadic]⟩

theorem base_proof (h : IsPadicTermComputable F) :
    IsPadicDefinable fun a p _ v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .base (t a), tailComplementSum.computable_natPair (Computable.const 1) ht,
    fun a p _ v => by simp only [h, ValuedFieldFormula.realizePadic]⟩

theorem padic_int_mem (h : IsPadicTermComputable F) :
    IsPadicDefinable fun a p _ v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .int (t a), tailComplementSum.computable_natPair (Computable.const 2) ht,
    fun a p _ v => by simp only [h, ValuedFieldFormula.realizePadic]⟩

end IsPadicTermComputable

end Computable2
