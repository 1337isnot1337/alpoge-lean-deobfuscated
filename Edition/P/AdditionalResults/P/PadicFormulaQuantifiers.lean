/- Reading edition
Proves closure of p-adic formula definability under connectives, bounded and list
quantifiers, and quantification over polynomials of bounded degree, then shows degree,
Galois action, and norm conditions are definable.
-/

import P.AdditionalResults.P.PadicTermDefinability
import P.AdditionalResults.P.PolynomialCriteriaForPadicBounds

namespace Computable2

variable {A : Type} [Primcodable A]
  {P Q : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop}

def extendSeqByList {Ω : Type} (w : List Ω) (v : ℕ → Ω) (i : ℕ) : Ω := w.getD i (v (i - w.length))

theorem prepend_nil {Ω : Type} (v : ℕ → Ω) : extendSeqByList [] v = v := by
  funext i; simp [extendSeqByList]

theorem prepend_cons {Ω : Type} (x : Ω) (w : List Ω) (v : ℕ → Ω) :
    extendSeqByList (x :: w) v = fun i => Nat.casesOn i x (extendSeqByList w v) := by
  funext i; cases i <;> simp [extendSeqByList]

theorem prepend_lt_length {Ω : Type} {w : List Ω} (v : ℕ → Ω) {i : ℕ} (h : i < w.length) :
    extendSeqByList w v i = w[i] := by
  simp [extendSeqByList, h]

theorem prepend_length_add {Ω : Type} {w : List Ω} {n : ℕ} (h : w.length = n) (v : ℕ → Ω) (i : ℕ) :
    extendSeqByList w v (n + i) = v i := by
  subst h; simp [extendSeqByList]

theorem IsPadicDefinable.of_iff (h : IsPadicDefinable P) (e : ∀ a p [Fact p.Prime] v, P a p v ↔ Q a p v) :
    IsPadicDefinable Q := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem IsPadicDefinable.negation (h : IsPadicDefinable P) : IsPadicDefinable fun a p _ v => ¬ P a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), tailComplementSum.computable_natPair (Computable.const 3) hφ,
    fun a p _ v => by simp only [h, ValuedFieldFormula.realizePadic]⟩

theorem IsPadicDefinable.conj2 (h : IsPadicDefinable P) (h' : IsPadicDefinable Q) :
    IsPadicDefinable fun a p _ v => P a p v ∧ Q a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), tailComplementSum.computable_natPair (Computable.const 4) (tailComplementSum.computable_natPair hφ hψ),
    fun a p _ v => by simp only [h, h', ValuedFieldFormula.realizePadic]⟩

theorem IsPadicDefinable.comp {B : Type} [Primcodable B] (h : IsPadicDefinable P) {g : B → A}
    (hg : Computable g) {l : B → List ℕ} (hl : Computable l) :
    IsPadicDefinable fun b p _ v => P (g b) p fun i => v ((l b).getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => .reindex2 (l b) (φ (g b)),
    tailComplementSum.computable_natPair (Computable.const 6) (tailComplementSum.computable_natPair (tailComplementSum.computable_encode hl) (hφ.comp hg)),
    fun a p _ v => by simp only [h, ValuedFieldFormula.realizePadic]⟩

theorem IsPadicDefinable.index {B : Type} [Primcodable B] (h : IsPadicDefinable P) {g : B → A}
    (hg : Computable g) : IsPadicDefinable fun b p _ v => P (g b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => φ (g b), hφ.comp hg, fun a p _ v => h _ p v⟩

theorem IsPadicDefinable.const {q : A → Prop} (hq : ComputablePred q) :
    IsPadicDefinable fun a _ _ _ => q a := by
  classical
  exact ((IsPadicTermComputable.ite_guard hq IsPadicTermComputable.zero28 IsPadicTermComputable.one2).eq IsPadicTermComputable.zero28).of_iff fun a p _ v => by
    by_cases h : q a <;> simp [h]

theorem realize_iterate_ex (p : ℕ) [Fact p.Prime] (n : ℕ) (φ : ValuedFieldFormula) (v : ℕ → PadicAlgCl p) :
    (ValuedFieldFormula.ex^[n] φ).realizePadic p v ↔ ∃ w : List (PadicAlgCl p), w.length = n ∧ φ.realizePadic p (extendSeqByList w v) := by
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

theorem IsPadicDefinable.exists_list (h : IsPadicDefinable P) {n : A → ℕ} (hn : Computable n) :
    IsPadicDefinable fun a p _ v => ∃ w : List (PadicAlgCl p), w.length = n a ∧ P a p (extendSeqByList w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => ValuedFieldFormula.ex^[n a] (φ a), (tailComplementSum.iterate (h := fun _ c => Nat.pair 5 c)
    (tailComplementSum.computable_natPair (Computable.const 5) Computable.snd) hn hφ).of_eq fun a => ?_,
    fun a p _ v => by simp only [h, realize_iterate_ex]⟩
  beta_reduce
  induction n a with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, ValuedFieldFormula.centeredMatrixOfCode]

theorem IsPadicDefinable.forall_mem_list2 {B : Type} [Primcodable B]
    {R : A × B → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop} (h : IsPadicDefinable R)
    {l : A → List B} (hl : Computable l) :
    IsPadicDefinable fun a p _ v => ∀ b ∈ l a, R (a, b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (tailComplementSum.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).centeredMatrixOfCode s))
      (s := fun _ => (ValuedFieldFormula.eq (.nat 0) (.nat 0)).centeredMatrixOfCode)
      (tailComplementSum.computable_natPair (Computable.const 4) (tailComplementSum.computable_natPair
        (hφ.comp (Computable.fst.pair (tailComplementSum.toPaired Computable.snd))) (tailComplementSum.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [ValuedFieldFormula.realizePadic]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem IsPadicDefinable.disjunction (h : IsPadicDefinable P) (h' : IsPadicDefinable Q) :
    IsPadicDefinable fun a p _ v => P a p v ∨ Q a p v :=
  (h.negation.conj2 h'.negation).negation.of_iff fun _ _ _ _ => by tauto

theorem IsPadicDefinable.imp_of_const (h : IsPadicDefinable P) (h' : IsPadicDefinable Q) :
    IsPadicDefinable fun a p _ v => P a p v → Q a p v :=
  (h.conj2 h'.negation).negation.of_iff fun _ _ _ _ => by tauto

theorem IsPadicDefinable.iff (h : IsPadicDefinable P) (h' : IsPadicDefinable Q) :
    IsPadicDefinable fun a p _ v => P a p v ↔ Q a p v :=
  ((h.imp_of_const h').conj2 (h'.imp_of_const h)).of_iff fun _ _ _ _ => by tauto

theorem IsPadicDefinable.forall_list (h : IsPadicDefinable P) {n : A → ℕ} (hn : Computable n) :
    IsPadicDefinable fun a p _ v => ∀ w : List (PadicAlgCl p), w.length = n a → P a p (extendSeqByList w v) :=
  (h.negation.exists_list hn).negation.of_iff fun _ _ _ _ => by simp

theorem IsPadicDefinable.exists_mem_list2 {B : Type} [Primcodable B] {R : PadicPredicate2 (A × B)} (h : IsPadicDefinable R)
    {l : A → List B} (hl : Computable l) : IsPadicDefinable fun a p _ v => ∃ b ∈ l a, R (a, b) p v :=
  (h.negation.forall_mem_list2 hl).negation.of_iff fun _ _ _ _ => by simp

theorem IsPadicDefinable.forall_lt2 {R : PadicPredicate2 (A × ℕ)} (h : IsPadicDefinable R) {n : A → ℕ} (hn : Computable n) :
    IsPadicDefinable fun a p _ v => ∀ i < n a, R (a, i) p v :=
  (h.forall_mem_list2 (tailComplementSum.computable_list_range4 hn)).of_iff fun _ _ _ _ => by simp

theorem IsPadicDefinable.exists_lt2 {R : PadicPredicate2 (A × ℕ)} (h : IsPadicDefinable R) {n : A → ℕ} (hn : Computable n) :
    IsPadicDefinable fun a p _ v => ∃ i < n a, R (a, i) p v :=
  (h.exists_mem_list2 (tailComplementSum.computable_list_range4 hn)).of_iff fun _ _ _ _ => by simp

theorem IsPadicDefinable.forall_finite3 {ι : Type} [Finite ι] {R : ι → PadicPredicate2 A} (h : ∀ i, IsPadicDefinable (R i)) :
    IsPadicDefinable fun a p _ v => ∀ i, R i a p v := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, IsPadicDefinable fun a p _ v => ∀ i ∈ s, R i a p v from
    (this Finset.univ).of_iff fun _ _ _ _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (IsPadicTermComputable.zero28.eq IsPadicTermComputable.zero28).of_iff fun _ _ _ _ => by simp
  | insert i s _ ih => exact ((h i).conj2 ih).of_iff fun _ _ _ _ => by simp

theorem IsPadicDefinable.exists_finite2 {ι : Type} [Finite ι] {R : ι → PadicPredicate2 A} (h : ∀ i, IsPadicDefinable (R i)) :
    IsPadicDefinable fun a p _ v => ∃ i, R i a p v :=
  (IsPadicDefinable.forall_finite3 fun i => (h i).negation).negation.of_iff fun _ _ _ _ => by simp

section
open Polynomial

noncomputable def evalCoeffPoly2 {Ω : Type} [Field Ω] (n : ℕ) (u : ℕ → Ω) (z : Ω) : Ω :=
  ∑ i ∈ Finset.range n, u i * z ^ i

theorem evalCoeffPoly_eq_aeval {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {n : ℕ} {u : ℕ → Ω} {g : F[X]}
    (hg : g.degree < n) (h : ∀ i < n, u i = algebraMap F Ω (g.coeff i)) :
    evalCoeffPoly2 n u = fun z => aeval z g := by
  funext z
  by_cases hGZero9 : g = 0
  · subst hGZero9
    exact (Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.1 hi)]).trans
      (map_zero _).symm
  rw [aeval_eq_sum_range' ((natDegree_lt_iff_degree_lt hGZero9).2 hg)]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi), Algebra.smul_def]

theorem IsPadicTermComputable.evalCoeffPoly2 {F : PadicTermFamily A} (h : IsPadicTermComputable F) {n : A → ℕ} (hn : Computable n) :
    IsPadicTermComputable fun a p _ v => evalCoeffPoly2 (n a) v (F a p v) :=
  IsPadicTermComputable.range_sum ((IsPadicTermComputable.coord3 Computable.snd).mul ((h.comp Computable.fst).pow Computable.snd)) hn

theorem IsPadicDefinable.exists_poly_with_coeff_cond {n : A → ℕ} (hn : Computable n)
    {C : A → ∀ (p : ℕ) [Fact p.Prime], ℕ → PadicAlgCl p → Prop}
    {R : A → ∀ (p : ℕ) [Fact p.Prime], (PadicAlgCl p → PadicAlgCl p) → (ℕ → PadicAlgCl p) → Prop}
    (hC : IsPadicDefinable fun (x : A × ℕ) p _ v => C x.1 p x.2 (v x.2))
    (hR : IsPadicDefinable fun a p _ v => R a p (evalCoeffPoly2 (n a) v) fun i => v (n a + i)) :
    IsPadicDefinable fun a p _ v => ∃ g : ℚ_[p][X], g.degree < n a ∧
      (∀ i < n a, C a p i (algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i))) ∧
      R a p (fun z => aeval z g) v := by
  refine (((((IsPadicTermComputable.coord3 Computable.snd).base_proof.conj2 hC).forall_lt2 hn).conj2 hR).exists_list hn).of_iff
    fun a p _ v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, h1, h2⟩
    choose! c hc using fun i hi => (h1 i hi).1
    have hCoeffEq42 : ∀ i < n a, extendSeqByList w v i = algebraMap ℚ_[p] (PadicAlgCl p)
        ((∑ i ∈ Finset.range (n a), monomial i (c i)).coeff i) := fun i hi => by
      simp [coeff_monomial, hi, hc i hi]
    have hd : (∑ i ∈ Finset.range (n a), monomial i (c i)).degree < n a :=
      (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
        simp [coeff_monomial, hm]
    refine ⟨_, hd, fun i hi => hCoeffEq42 i hi ▸ (h1 i hi).2, ?_⟩
    simpa only [evalCoeffPoly_eq_aeval hd hCoeffEq42, prepend_length_add hw] using h2
  · rintro ⟨g, hg, h1, h2⟩
    have hw : ((List.range (n a)).map fun i =>
      algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i)).length = n a := by simp
    have hCoeffEq42 : ∀ i < n a, extendSeqByList ((List.range (n a)).map fun i =>
        algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i)) v i =
        algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i) := fun i hi => by
      rw [prepend_lt_length _ (hw.symm ▸ hi)]; simp
    refine ⟨_, hw, fun i hi => ⟨⟨_, (hCoeffEq42 i hi).symm⟩, (hCoeffEq42 i hi).symm ▸ h1 i hi⟩, ?_⟩
    simpa only [evalCoeffPoly_eq_aeval hg hCoeffEq42, prepend_length_add hw] using h2

theorem IsPadicDefinable.exists_poly {n : A → ℕ} (hn : Computable n)
    {R : A → ∀ (p : ℕ) [Fact p.Prime], (PadicAlgCl p → PadicAlgCl p) → (ℕ → PadicAlgCl p) → Prop}
    (hR : IsPadicDefinable fun a p _ v => R a p (evalCoeffPoly2 (n a) v) fun i => v (n a + i)) :
    IsPadicDefinable fun a p _ v => ∃ g : ℚ_[p][X], g.degree < n a ∧ R a p (fun z => aeval z g) v :=
  (IsPadicDefinable.exists_poly_with_coeff_cond hn (C := fun _ _ _ _ z => z = z)
    ((IsPadicTermComputable.coord3 Computable.snd).eq (IsPadicTermComputable.coord3 Computable.snd)) hR).of_iff fun _ _ _ _ => by simp

end

theorem adjoin_degree_galois_definable :
    IsPadicDefinable fun (a : ℕ × List (ℕ × ℕ)) p _ v =>
      Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] {z | ∃ x ∈ a.2, z = v x.1}) ≤ a.1 ∧
      ∃ γ ∈ Invariant2 (Set.range (algebraMap ℚ_[p] (PadicAlgCl p))), ∀ x ∈ a.2, γ (v x.1) = v x.2 := by
  have h1 := IsPadicDefinable.exists_poly (A := ℕ × List (ℕ × ℕ)) Computable.fst
    (R := fun a _ _ f v => f (v 0) = v 0 ^ a.1)
    (((IsPadicTermComputable.coord3 (by fun_prop)).evalCoeffPoly2 Computable.fst).eq
      ((IsPadicTermComputable.coord3 (by fun_prop)).pow Computable.fst))
  have h2 := IsPadicDefinable.exists_poly (A := ℕ × List (ℕ × ℕ)) (n := fun a => a.1 + 1) (by fun_prop)
    (R := fun a _ _ f v => f (v 0) = 0 ∧ f (v 1) ≠ 0)
    ((((IsPadicTermComputable.coord3 (by fun_prop)).evalCoeffPoly2 (by fun_prop)).eq IsPadicTermComputable.zero28).conj2
      (((IsPadicTermComputable.coord3 (by fun_prop)).evalCoeffPoly2 (by fun_prop)).eq IsPadicTermComputable.zero28).negation)
  have hn : Computable fun a : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => a.1.1 := tailComplementSum.toPaired Computable.fst
  have h3 := IsPadicDefinable.exists_poly hn
    (R := fun a _ _ f v => f (v 0) = v (2 + a.2.1) ∧ f (v 1) = v (2 + a.2.2))
    ((((IsPadicTermComputable.coord3 (tailComplementSum.add hn (Computable.const 0))).evalCoeffPoly2 hn).eq
        (IsPadicTermComputable.coord3 (tailComplementSum.add hn (tailComplementSum.add (Computable.const 2) (tailComplementSum.toPaired Computable.snd))))).conj2
      (((IsPadicTermComputable.coord3 (tailComplementSum.add hn (Computable.const 1))).evalCoeffPoly2 hn).eq
        (IsPadicTermComputable.coord3 (tailComplementSum.add hn (tailComplementSum.add (Computable.const 2) (tailComplementSum.snd Computable.snd))))))
  refine ((h1.conj2 (h2.negation.conj2 (h3.forall_mem_list2 Computable.snd))).exists_list (Computable.const 2)).of_iff
    fun a p _ v => ?_
  rw [PolynomialWitnesses.finrank_adjoin_le_and_exists_aut_iff a.2 (fun x => v x.1) (fun x => v x.2) a.1]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨extendSeqByList w v 0, extendSeqByList w v 1, by simpa only [prepend_length_add hw] using h⟩
  · rintro ⟨θ, θ', h⟩
    exact ⟨[θ, θ'], rfl, by simp only [prepend_length_add (w := [θ, θ']) (n := 2) rfl]; exact h⟩

theorem minpoly_degree_norm_definable :
    IsPadicDefinable fun (a : ℕ × ℕ) p _ v =>
      (minpoly ℚ_[p] (v 0)).natDegree ≤ a.1 ∧ ‖v 0‖ < ‖(2 : PadicAlgCl p)‖ ^ a.2 := by
  have h1 := IsPadicDefinable.exists_poly_with_coeff_cond (A := (ℕ × ℕ) × ℕ) Computable.snd
    (C := fun a p _ i c => c = 0 ∨ ¬ ∃ z : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) z =
      2 ^ (a.1.2 * (a.2 - i)) / c)
    (R := fun a _ _ f v => f (v 0) = v 0 ^ a.2)
    (((IsPadicTermComputable.coord3 Computable.snd).eq IsPadicTermComputable.zero28).disjunction
      (((IsPadicTermComputable.ofNat3 2).pow (tailComplementSum.mul (tailComplementSum.snd (tailComplementSum.toPaired Computable.fst))
        (tailComplementSum.sub2 (tailComplementSum.snd Computable.fst) Computable.snd))).isBetweenAt_of_affine (IsPadicTermComputable.coord3 Computable.snd)).padic_int_mem.negation)
    (((IsPadicTermComputable.coord3 (tailComplementSum.add Computable.snd (Computable.const 0))).evalCoeffPoly2 Computable.snd).eq
      ((IsPadicTermComputable.coord3 (tailComplementSum.add Computable.snd (Computable.const 0))).pow Computable.snd))
  refine (h1.exists_lt2 (n := fun a => a.1 + 1) (by fun_prop)).of_iff fun a p _ v => ?_
  rw [PolynomialWitnesses.degree_norm_lt_iff_exists_poly _ _ (pow_pos (norm_pos_iff.2 two_ne_zero) _)]
  simp only [PolynomialWitnesses.zero_or_div_not_integral_iff_norm_lt, ← pow_mul]

theorem IsPadicDefinable.computablePred_eval [Primcodable AlgNumbers] {e : PadicEmbeddings} (he : Vojta e) (h : IsPadicDefinable P) :
    ComputablePred fun x : A × ℕ × List AlgNumbers =>
      ∃ _ : Fact x.2.1.Prime, P x.1 x.2.1 fun i => e x.2.1 (x.2.2.getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine (tailComplementSum.pred_comp he.sat (g := fun x : A × ℕ × List AlgNumbers => ((x.2.1, (φ x.1).centeredMatrixOfCode), x.2.2))
    (((tailComplementSum.toPaired Computable.snd).pair (hφ.comp Computable.fst)).pair (tailComplementSum.snd Computable.snd))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h _ _ _).2 (ValuedFieldFormula.eq_of_encode_eq e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h _ _ _).1 hs⟩

end Computable2
