/- Reading edition
Proves that every formula without distinguished subsets defines a constructible condition
over algebraically closed fields, builds universal closures and root-existence axioms
characterizing algebraic closedness, and realizes primes as kernels of evaluations.
-/

import P.AdditionalResults.S.SemicomputableWitnessesAndDefinability

namespace Computable2

open Computable2.K MvPolynomial

theorem constructible_subst_terms {ι : Type} {f g : FieldTerm}
    (hf : IsConstructiblePredicate2 (fun _ _ _ x => x none = f.eval fun i => x (some i) : Computable2.K.FieldPredicate ℤ (Option ℕ)))
    (hg : IsConstructiblePredicate2 (fun _ _ _ x => x none = g.eval fun i => x (some i) : Computable2.K.FieldPredicate ℤ (Option ℕ))) (s : ℕ → ι)
    {Q : ∀ (Ω : Type) [Field Ω], (ι → Ω) → Ω → Ω → Prop}
    (hQ : IsConstructiblePredicate2 (fun Ω _ _ x => Q Ω (fun i => x (.inl i)) (x (.inr true)) (x (.inr false)) :
      Computable2.K.FieldPredicate ℤ (ι ⊕ Bool))) :
    IsConstructiblePredicate2 (fun Ω _ _ x => Q Ω x (f.eval fun i => x (s i)) (g.eval fun i => x (s i)) : Computable2.K.FieldPredicate ℤ ι) :=
  (IsConstructiblePredicate2.ex (P := fun Ω _ _ x (y : Bool → Ω) => (y true = f.eval fun i => x (s i)) ∧
      (y false = g.eval fun i => x (s i)) ∧ Q Ω x (y true) (y false))
    ((hf.comp_reindex3 fun o => o.elim (.inr true) fun i => .inl (s i)).conj2
      ((hg.comp_reindex3 fun o => o.elim (.inr false) fun i => .inl (s i)).conj2 hQ))).congr
    fun _ _ _ _ _ => ⟨fun ⟨_, a, b, c⟩ => a ▸ b ▸ c, fun c => ⟨fun t => cond t _ _, rfl, rfl, c⟩⟩

theorem constructible_term_graph (t : FieldTerm) :
    IsConstructiblePredicate2 (fun _ _ _ x => x none = t.eval fun i => x (some i) : Computable2.K.FieldPredicate ℤ (Option ℕ)) := by
  induction t with
  | var i => exact (IsConstructiblePredicate2.eq (X none) (X (some i))).congr fun _ _ _ _ _ => by simp [FieldTerm.eval]
  | nat n => exact (IsConstructiblePredicate2.eq (X none) n).congr fun _ _ _ _ _ => by simp [FieldTerm.eval]
  | add a b ha hb =>
    exact constructible_subst_terms ha hb some (Q := fun _ _ x y z => x none = y + z)
      ((IsConstructiblePredicate2.eq (X (.inl none)) (X (.inr true) + X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | mul a b ha hb =>
    exact constructible_subst_terms ha hb some (Q := fun _ _ x y z => x none = y * z)
      ((IsConstructiblePredicate2.eq (X (.inl none)) (X (.inr true) * X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | neg a ha =>
    exact constructible_subst_terms ha ha some (Q := fun _ _ x y _ => x none = -y)
      ((IsConstructiblePredicate2.eq (X (.inl none)) (-X (.inr true))).congr fun _ _ _ _ _ => by simp)
  | inv a ha =>
    refine constructible_subst_terms ha ha some (Q := fun _ _ x y _ => x none = y⁻¹)
      (((IsConstructiblePredicate2.eq (X (.inl none) * X (.inr true)) 1).disjunction ((IsConstructiblePredicate2.eq (X (.inl none)) 0).conj2
        (IsConstructiblePredicate2.eq (X (.inr true)) 0))).congr fun _ _ _ _ x => ?_)
    simp only [eval₂_mul, eval₂_X, eval₂_one, eval₂_zero]
    refine ⟨?_, fun h => ?_⟩
    · rintro (h | ⟨h, k⟩)
      · exact eq_inv_of_mul_eq_one_left h
      · rw [h, k, inv_zero]
    · by_cases k : x (.inr true) = 0 <;> simp [h, k]

theorem constructible_formula (φ : ValuedFieldFormula) : IsConstructiblePredicate2 (fun _ _ _ x => φ.realize3 ∅ ∅ x : Computable2.K.FieldPredicate ℤ ℕ) := by
  induction φ with
  | eq a b =>
    exact constructible_subst_terms (constructible_term_graph a) (constructible_term_graph b) id (Q := fun _ _ _ y z => y = z)
      ((IsConstructiblePredicate2.eq (X (.inr true)) (X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | base a => exact IsConstructiblePredicate2.const False
  | int a => exact IsConstructiblePredicate2.const False
  | not a ha => exact ha.negation
  | and a b ha hb => exact ha.conj2 hb
  | ex a ha =>
    refine IsConstructiblePredicate2.exists_option (P := fun Ω _ _ x y => a.realize3 ∅ ∅ fun i => Nat.casesOn (motive := fun _ => Ω) i y x)
      ((ha.comp_reindex3 fun i => Nat.casesOn (motive := fun _ => Option ℕ) i none some).congr fun _ _ _ _ x => iff_of_eq ?_)
    congr 1
    funext i
    cases i <;> rfl
  | reindex2 l a ha => exact ha.comp_reindex3 fun i => l.getD i 0

section
variable {Ω : Type} [Field Ω] {P O : Set Ω}

theorem holds_iterate_ex_iff (n : ℕ) (φ : ValuedFieldFormula) (v : ℕ → Ω) :
    (ValuedFieldFormula.ex^[n] φ).realize3 P O v ↔ ∃ w : List Ω, w.length = n ∧ φ.realize3 P O (extendSeqByList w v) := by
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

def universalClosure (φ : ValuedFieldFormula) : ValuedFieldFormula := .not (ValuedFieldFormula.ex^[φ.centeredMatrixOfCode + 1] φ.not)

theorem holds_universalClosure_iff (φ : ValuedFieldFormula) (v : ℕ → Ω) : (universalClosure φ).realize3 P O v ↔ ∀ w, φ.realize3 P O w := by
  rw [universalClosure, ValuedFieldFormula.realize3, holds_iterate_ex_iff]
  refine ⟨fun h w => by_contra fun k => h ⟨(List.range (φ.centeredMatrixOfCode + 1)).map w, by simp, fun c => k ?_⟩,
    fun h ⟨_, _, k⟩ => k (h _)⟩
  refine (Completeness2.formula_eval_congr_le_code φ fun i hi => ?_).1 c
  simp [extendSeqByList, Nat.lt_succ_of_le hi]

def monicPolyTerm (l : List ℕ) : FieldTerm :=
  l.foldr (fun i s => .add (.mul s (.var 0)) (.var (i + 1))) (.nat 1)

theorem eval_monicPolyTerm (n : ℕ) (x : Ω) (v : ℕ → Ω) : (monicPolyTerm (List.range n)).eval (fun i => Nat.casesOn i x v) =
    x ^ n + ∑ i ∈ Finset.range n, v i * x ^ i := by
  suffices ∀ s : FieldTerm, ((List.range n).foldr (fun i s => FieldTerm.add (.mul s (.var 0)) (.var (i + 1))) s).eval
      (fun i => Nat.casesOn i x v) = s.eval (fun i => Nat.casesOn i x v) * x ^ n +
        ∑ i ∈ Finset.range n, v i * x ^ i by simpa [FieldTerm.eval, monicPolyTerm] using this (.nat 1)
  induction n with
  | zero => simp
  | succ n ih =>
    intro s
    rw [List.range_succ, List.foldr_append, ih, Finset.sum_range_succ]
    simp only [List.foldr, FieldTerm.eval, Nat.rec_zero]
    ring

def rootExistenceAxiom (n : ℕ) : ValuedFieldFormula := .and (.and (.not (.base (.var 0))) (.not (.int (.var 0))))
  (.ex (.eq (monicPolyTerm (List.range (n + 1))) (.nat 0)))

open Polynomial in
theorem forall_rootAxiom_iff_algClosed : (∀ n v, (rootExistenceAxiom n).realize3 P O v) ↔ P = ∅ ∧ O = ∅ ∧ IsAlgClosed Ω := by
  have e (n) (v : ℕ → Ω) : (rootExistenceAxiom n).realize3 P O v ↔ (v 0 ∉ P ∧ v 0 ∉ O) ∧
      ∃ x, x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), v i * x ^ i = 0 :=
    and_congr_right' (exists_congr fun x => by rw [← eval_monicPolyTerm, ← Nat.cast_zero (R := Ω)]; rfl)
  simp only [e]
  refine ⟨fun h => ⟨Set.eq_empty_of_forall_notMem fun x => (h 0 fun _ => x).1.1,
    Set.eq_empty_of_forall_notMem fun x => (h 0 fun _ => x).1.2,
    .of_exists_root _ fun p m i => ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero i.natDegree_pos.ne'
    obtain ⟨x, hx⟩ := (h n p.coeff).2
    refine ⟨x, ?_⟩
    rw [m.as_sum, hn]
    simpa [Polynomial.eval_finsetSum] using hx
  · rintro ⟨rfl, rfl, _⟩ n v
    refine ⟨⟨id, id⟩, ?_⟩
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), Polynomial.C (v i) * Polynomial.X ^ i) (by
        rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
        · exact_mod_cast n.succ_ne_zero
        · rw [degree_X_pow]
          refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi =>
            (degree_C_mul_X_pow_le _ _).trans_lt ?_)
          exact_mod_cast Finset.mem_range.1 hi)
    exact ⟨x, by simpa [Polynomial.eval_finsetSum] using hx⟩

end

variable {A : Type} [Primcodable A]

theorem rePred_valid_in_algClosed {φ : A → ValuedFieldFormula} (h : Computable fun a => (φ a).centeredMatrixOfCode) :
    REPred fun a => ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (v : ℕ → Ω), (φ a).realize3 ∅ ∅ v := by
  have h1 : Computable fun x : ℕ × ℕ => (monicPolyTerm (List.range (x.2 + 1))).centeredMatrixOfCode :=
    (tailComplementSum.foldr (f := fun x : ℕ × ℕ => List.range (x.2 + 1)) (by fun_prop)
      (h := fun _ i s => Nat.pair 2 (Nat.pair (Nat.pair 3 (Nat.pair s (Nat.pair 0 0)))
        (Nat.pair 0 (i + 1)))) (s := fun _ => Nat.pair 1 1) (by fun_prop) (by fun_prop)).of_eq
      fun x => by
        rw [monicPolyTerm]
        induction List.range (x.2 + 1) with
        | nil => rfl
        | cons b l ih => rw [List.foldr_cons, ih]; rfl
  have h2 : Computable fun x : ℕ × ℕ => (rootExistenceAxiom x.2).centeredMatrixOfCode :=
    tailComplementSum.computable_natPair (.const 4) (tailComplementSum.computable_natPair (.const _) (tailComplementSum.computable_natPair (.const 5)
      (tailComplementSum.computable_natPair (.const 0) (tailComplementSum.computable_natPair h1 (.const _)))))
  have h3 : Computable fun a => (universalClosure (φ a)).centeredMatrixOfCode :=
    tailComplementSum.computable_natPair (.const 3) ((tailComplementSum.iterate (h := fun _ c => Nat.pair 5 c)
      (tailComplementSum.computable_natPair (.const 5) Computable.snd) (tailComplementSum.add h (.const 1)) (tailComplementSum.computable_natPair (.const 3) h)).of_eq
        fun a => by
          induction (φ a).centeredMatrixOfCode + 1 with
          | zero => rfl
          | succ n ih => simp only [Function.iterate_succ_apply', ih, ValuedFieldFormula.centeredMatrixOfCode])
  refine (ComputableAlg.rePred_comp (re_pred_semantic_consequence h2) ((Computable.const 0).pair h3)).of_eq fun a =>
    ⟨?_, fun k => ⟨_, rfl, fun Ω _ P O m => ?_⟩⟩
  · rintro ⟨ψ, e, k⟩ Ω _ _
    rw [encode_injective2 e] at k
    exact (holds_universalClosure_iff _ _).1 (k Ω ∅ ∅ (forall_rootAxiom_iff_algClosed.2 ⟨rfl, rfl, ‹_›⟩))
  · obtain ⟨rfl, rfl, _⟩ := forall_rootAxiom_iff_algClosed.1 m
    exact (holds_universalClosure_iff _ _).2 (k Ω)

theorem exists_algClosed_point_of_prime (q : PrimeSpectrum (MvPolynomial ℕ ℤ)) : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω)
    (x : ℕ → Ω), RingHom.ker (eval₂Hom (Int.castRingHom Ω) x) = q.asIdeal := by
  let L := AlgebraicClosure (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal))
  let l : MvPolynomial ℕ ℤ →+* L := ((algebraMap _ L).comp
    (algebraMap _ (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal)))).comp (Ideal.Quotient.mk q.asIdeal)
  refine ⟨L, _, inferInstance, fun i => l (X i), ?_⟩
  rw [show eval₂Hom (Int.castRingHom L) (fun i => l (X i)) = l from
    ringHom_ext (fun a => by simp) fun i => by simp,
    RingHom.ker_comp_of_injective _ (f := (algebraMap _ L).comp _)
      ((algebraMap (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal)) L).injective.comp (IsFractionRing.injective _ _)),
    Ideal.mk_ker]

end Computable2
