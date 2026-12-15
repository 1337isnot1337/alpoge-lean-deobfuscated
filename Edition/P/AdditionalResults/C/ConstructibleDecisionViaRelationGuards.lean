/- Reading edition
Shows that formulas over algebraically closed fields with interleaved generator constants
define constructible sets, encodes ring relations among generators as guarded formulas,
and derives computable decision procedures for definable families.
-/

import P.AdditionalResults.C.ClosurePropertiesOfDefinability
import P.AdditionalResults.F.FirstOrderFormulasDefineConstructibleSets

set_option linter.unusedSectionVars false

namespace Computable2

open Computable2.K MvPolynomial

variable [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] {R : Type} [CommRing R] [Algebra R AlgNumbers] [ComputablyEnumerable R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

theorem formula_interleaved_isConstructible (φ : ValuedFieldFormula) : IsConstructiblePredicate2 (fun _ _ e v => φ.realize3 ∅ ∅ (assignment2 e v) : Computable2.K.FieldPredicate R ℕ) :=
  ((constructible_formula φ).subst (Int.castRingHom R)
    fun i => if i % 2 = 0 then X (i / 2) else C (genSeq (i / 2))).congr fun _ _ _ e x => iff_of_eq (by
      congr 1
      funext i
      rw [assignment2]
      split_ifs <;> simp)

abbrev RelationTuple : Type := ℕ × ℕ × ℕ × ℕ × ℕ

def satisfiesRelation {S : Type} [CommRing S] (t : RelationTuple) (w : ℕ → S) : Prop :=
  w t.1 * w t.2.1 + w t.2.2.1 = w t.2.2.2.1 + t.2.2.2.2

def relationFormula (t : RelationTuple) : ValuedFieldFormula := .eq (.add (.mul (.var (2 * t.1 + 1)) (.var (2 * t.2.1 + 1)))
  (.var (2 * t.2.2.1 + 1))) (.add (.var (2 * t.2.2.2.1 + 1)) (.nat t.2.2.2.2))

def implyFromRelations (L : List RelationTuple) (φ : ValuedFieldFormula) : ValuedFieldFormula := L.foldr (fun t s => .not (.and (relationFormula t) s.not)) φ

theorem holds_implyFromRelations_iff {K : Type} [Field K] (L : List RelationTuple) (φ : ValuedFieldFormula) (v : ℕ → K) : (implyFromRelations L φ).realize3 ∅ ∅ v ↔
    ((∀ t ∈ L, satisfiesRelation t fun i => v (2 * i + 1)) → φ.realize3 ∅ ∅ v) := by
  induction L with
  | nil => simp [implyFromRelations]
  | cons t L ih =>
    rw [List.forall_mem_cons, and_imp, ← ih]
    exact not_and_not_right

theorem exists_ringHom_of_relations {K : Type} [Field K] {w : ℕ → K} (h : ∀ t, satisfiesRelation t (genSeq (R := R)) → satisfiesRelation t w) :
    ∃ e : R →+* K, ∀ i, e (genSeq i) = w i := by
  choose g hg using ComputablyEnumerable.surj (R := R)
  have z : w (g 0) = 0 := by simpa [satisfiesRelation] using h (g 0, g 0, g 0, g 0, 0) (by simp [satisfiesRelation, hg])
  have o : w (g 1) = 1 := by simpa [satisfiesRelation, z] using h (g 0, g 0, g 1, g 0, 1) (by simp [satisfiesRelation, hg])
  exact ⟨{ toFun a := w (g a)
           map_one' := o
           map_zero' := z
           map_mul' a b := by
             simpa [satisfiesRelation, z, eq_comm] using h (g a, g b, g 0, g (a * b), 0) (by simp [satisfiesRelation, hg])
           map_add' a b := by
             simpa [satisfiesRelation, o, eq_comm] using h (g 1, g a, g b, g (a + b), 0) (by simp [satisfiesRelation, hg]) },
    fun i => by simpa [satisfiesRelation, z] using h (g 0, g 0, g (genSeq i), i, 0) (by simp [satisfiesRelation, hg])⟩

theorem exists_relations_of_forall_holds {φ : ValuedFieldFormula} (h : ∀ (c : AlgClosedExtension R) v, φ.realize3 ∅ ∅ (assignment2 c.e v)) : ∃ L : List RelationTuple,
    (∀ t ∈ L, satisfiesRelation t (genSeq (R := R))) ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (v : ℕ → K),
      (implyFromRelations L φ).realize3 ∅ ∅ v := by
  obtain ⟨C, h1, h2⟩ := (constructible_formula φ).negation
  let p (t : RelationTuple) : MvPolynomial ℕ ℤ := X (2 * t.1 + 1) * X (2 * t.2.1 + 1) + X (2 * t.2.2.1 + 1) -
    (X (2 * t.2.2.2.1 + 1) + (t.2.2.2.2 : MvPolynomial ℕ ℤ))
  have hp {K : Type} [Field K] (v : ℕ → K) (t) : p t ∈ RingHom.ker (eval₂Hom (Int.castRingHom K) v) ↔
      satisfiesRelation t fun i => v (2 * i + 1) := by simp [p, satisfiesRelation, sub_eq_zero]
  obtain ⟨S, hS⟩ := exists_finite_subcover_constructible h1 (α := {t // satisfiesRelation t (genSeq (R := R))})
    (U := fun t => PrimeSpectrum.basicOpen (p t.1))
    (fun _ => PrimeSpectrum.isConstructible_basicOpen) fun q hq => by
      obtain ⟨K, _, _, x, e⟩ := exists_algClosed_point_of_prime q
      by_contra n
      obtain ⟨f, hf⟩ := exists_ringHom_of_relations (R := R) (w := fun i => x (2 * i + 1)) fun t ht =>
        (hp x t).1 (by_contra fun m => n (Set.mem_iUnion.2 ⟨⟨t, ht⟩, fun u => m (e.ge u)⟩))
      refine (h2 K (Int.castRingHom K) x).2 (by rwa [show q = ⟨_, _⟩ from PrimeSpectrum.ext e.symm] at hq) ?_
      convert h ⟨K, f⟩ fun i => x (2 * i) using 1
      funext i
      rw [assignment2, hf]
      split_ifs <;> congr 1 <;> omega
  refine ⟨S.toList.map Subtype.val, fun t ht => ?_, fun K _ _ v => (holds_implyFromRelations_iff _ _ _).2 fun k =>
    by_contra fun n => ?_⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
    exact s.2
  · obtain ⟨t, m, u⟩ := Set.mem_iUnion₂.1 (hS ((h2 K (Int.castRingHom K) v).1 n))
    exact u ((hp v _).2 (k _ (List.mem_map_of_mem (Finset.mem_toList.2 m))))

theorem IsFormulaDefinable.valid {P : A → ∀ c : AlgClosedExtension R, (ℕ → c.Ω) → Prop} (h : IsFormulaDefinable AlgClosedExtension.e P) :
    REPred fun a => ∀ c v, P a c v := by
  obtain ⟨φ, hφ, h⟩ := h
  have d := ComputablyEnumerable.comp (R := R)
  have h1 : ComputablePred fun t : RelationTuple => satisfiesRelation t fun i => algebraMap R AlgNumbers (genSeq i) :=
    tailComplementSum.pred_eq (tailComplementSum.computable_add7 (tailComplementSum.computable_mul9 (d.comp (by fun_prop)) (d.comp (by fun_prop))) (d.comp (by fun_prop)))
      (tailComplementSum.computable_add7 (d.comp (by fun_prop)) (tailComplementSum.computable_natCast (by fun_prop)))
  have v {g : RelationTuple → ℕ} (hg : Computable g) : Computable fun t => (FieldTerm.var (2 * g t + 1)).centeredMatrixOfCode :=
    tailComplementSum.computable_natPair (.const 0) (tailComplementSum.add (tailComplementSum.mul (.const 2) hg) (.const 1))
  have h2 : Computable fun t : RelationTuple => (relationFormula t).centeredMatrixOfCode :=
    tailComplementSum.computable_natPair (.const 0) (tailComplementSum.computable_natPair (tailComplementSum.computable_natPair (.const 2) (tailComplementSum.computable_natPair (tailComplementSum.computable_natPair (.const 3)
      (tailComplementSum.computable_natPair (v .fst) (v (tailComplementSum.toPaired .snd)))) (v (tailComplementSum.toPaired (tailComplementSum.snd .snd)))))
      (tailComplementSum.computable_natPair (.const 2) (tailComplementSum.computable_natPair (v (tailComplementSum.toPaired (tailComplementSum.snd (tailComplementSum.snd .snd))))
        (tailComplementSum.computable_natPair (.const 1) (tailComplementSum.snd (tailComplementSum.snd (tailComplementSum.snd .snd)))))))
  have h3 : Computable fun x : A × List RelationTuple => (implyFromRelations x.2 (φ x.1)).centeredMatrixOfCode :=
    (tailComplementSum.foldr Computable.snd (h := fun _ t s => Nat.pair 3 (Nat.pair 4
      (Nat.pair (relationFormula t).centeredMatrixOfCode (Nat.pair 3 s)))) (s := fun x => (φ x.1).centeredMatrixOfCode)
      (tailComplementSum.computable_natPair (.const 3) (tailComplementSum.computable_natPair (.const 4) (tailComplementSum.computable_natPair (h2.comp (tailComplementSum.toPaired Computable.snd))
        (tailComplementSum.computable_natPair (.const 3) (tailComplementSum.snd Computable.snd))))) (hφ.comp Computable.fst)).of_eq fun x => by
      rw [implyFromRelations]
      induction x.2 with
      | nil => rfl
      | cons b l ih => rw [List.foldr_cons, ih]; rfl
  have e (t : RelationTuple) : (satisfiesRelation t fun i => algebraMap R AlgNumbers (genSeq i)) ↔ satisfiesRelation t (genSeq (R := R)) := by
    rw [satisfiesRelation, satisfiesRelation, ← (ComputablyEnumerable.inj (R := R)).eq_iff]
    simp
  refine (ComputableAlg.re_pred_exists (ComputableAlg.rePred_and (tailComplementSum.pred_forall_mem_list (r := fun _ t => satisfiesRelation t fun i => algebraMap R AlgNumbers (genSeq i))
    (tailComplementSum.pred_comp h1 Computable.snd) Computable.snd).to_re
    (rePred_valid_in_algClosed h3))).of_eq fun a => ⟨?_, fun k => ?_⟩
  · rintro ⟨L, encode_nat3, encode_add⟩ c v
    refine (h a c v).2 ((holds_implyFromRelations_iff _ _ _).1 (encode_add c.Ω _) fun t ht => ?_)
    have o (i : ℕ) : assignment2 c.e v (2 * i + 1) = c.e (genSeq i) := by
      rw [assignment2, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
    simpa [satisfiesRelation, o] using congrArg c.e ((e t).1 (encode_nat3 t ht))
  · obtain ⟨L, encode_nat3, encode_add⟩ := exists_relations_of_forall_holds fun c v => (h a c v).1 (k c v)
    exact ⟨L, fun t ht => (e t).2 (encode_nat3 t ht), encode_add⟩

omit [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] in
theorem exists_index_list_of_finite (ι : Type) [Finite ι] : ∃ (n : ι → ℕ) (l : List (Option ι)),
    ∀ k, l.getD (n k) none = some k := by
  obtain ⟨r, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨fun k => σ k, List.ofFn fun j => some (σ.symm j), fun k => by simp⟩

theorem IsUniformlyDefinable.valid [Finite ι] {P : A → ∀ c : AlgClosedExtension R, (ι → c.Ω) → Prop} (h : IsUniformlyDefinable AlgClosedExtension.e P) :
    REPred fun a => ∀ c x, P a c x := by
  obtain ⟨n, l, hn⟩ := exists_index_list_of_finite ι
  refine (h n).valid.of_eq fun a => ⟨fun k c x => ?_, fun k c v => k c _⟩
  simpa only [hn, Option.elim] using k c fun i => (l.getD i none).elim 0 x

theorem IsUniformlyDefinable.lift [Finite ι] [∀ i, IsAlgClosed (Ω i)] {P : A → ∀ i, (ι → Ω i) → Prop} (h : IsUniformlyDefinable e P) :
    ∃ Q : A → Computable2.K.FieldPredicate R ι, IsUniformlyDefinable AlgClosedExtension.e (fun a c x => Q a c.Ω c.e x) ∧ (∀ a, IsConstructiblePredicate2 (Q a)) ∧
      ∀ a i x, P a i x ↔ Q a (Ω i) (e i) x := by
  obtain ⟨n, l, hn⟩ := exists_index_list_of_finite ι
  obtain ⟨φ, hφ, h⟩ := h n
  refine ⟨fun a _ _ e x => (φ a).realize3 ∅ ∅ (assignment2 e fun i => (l.getD i none).elim 0 x), ?_,
    fun a => ?_, fun a i x => ?_⟩
  · have b : IsFormulaDefinable AlgClosedExtension.e fun a (c : AlgClosedExtension R) v => (φ a).realize3 ∅ ∅ (assignment2 c.e v) := ⟨φ, hφ, fun _ _ _ => .rfl⟩
    have k : IsUniformlyDefinable AlgClosedExtension.e fun a (c : AlgClosedExtension R) (x : Option ι → c.Ω) =>
        (φ a).realize3 ∅ ∅ (assignment2 c.e fun i => x (l.getD i none)) := fun m =>
      (b.reindex2 (g := fun y => (l.map m).getD y.2 (m none))
        (tailComplementSum.list_get_default (.const _) Computable.snd (.const _))).congr fun _ _ _ => by
          simp only [List.getD_map]
    exact k.subst (t := fun o _ _ x => o.elim 0 x) fun o => by
      cases o
      exacts [IsUniformlyComputable2.zero28, IsUniformlyComputable2.coord3 _]
  · refine ((formula_interleaved_isConstructible (φ a)).subst (RingHom.id R) fun i => (l.getD i none).elim 0 X).congr
      fun _ _ _ e x => iff_of_eq ?_
    congr 2
    funext i
    cases l.getD i none <;> simp
  · simpa only [hn, Option.elim] using h a i fun i => (l.getD i none).elim 0 x

theorem IsUniformlyDefinable.def [Finite ι] {P : A → Computable2.K.FieldPredicate R ι} (h : IsUniformlyDefinable AlgClosedExtension.e fun a c x => P a c.Ω c.e x) (a : A) :
    IsConstructiblePredicate2 (P a) := by
  obtain ⟨Q, -, h2, h3⟩ := h.lift
  exact (h2 a).congr fun K _ _ e x => (h3 a ⟨K, e⟩ x).symm

variable {K K' : Type} [Field K] [IsAlgClosed K] [Field K'] [IsAlgClosed K'] {ε : AlgNumbers →+* K}

theorem IsUniformlyDefinable.decide [Finite ι] {P : A → (ι → K) → Prop}
    (h : IsUniformlyDefinable (Ω := fun _ => K) (FieldInequalityAt ε) fun a _ x => P a x) : ComputablePred fun a => ∀ x, P a x := by
  obtain ⟨Q, h1, h2, h3⟩ := h.lift
  have t (a) (c : AlgClosedExtension AlgNumbers) : (∀ x, P a x) ↔ ∀ x, Q a c.Ω c.e x :=
    (forall_congr' (h3 a ⟨⟩)).trans (IsConstructiblePredicate2.transfer (P := fun Ω _ e => ∀ x, Q a Ω e x)
      (IsConstructiblePredicate2.all (P := fun Ω _ e _ x => Q a Ω e x) ((h2 a).comp_reindex3 Sum.inr)) fun _ => by simp)
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨h1.valid.of_eq fun a =>
    ⟨fun k => (t a ⟨K, ε⟩).2 (k _), fun k c => (t a c).1 k⟩,
    (IsUniformlyDefinable.all (ι := Empty) (P := fun a c _ x => Q a c.Ω c.e x)
      (h1.comp_reindex3 Sum.inr)).negation.valid.of_eq fun a =>
    ⟨fun k m => k ⟨K, ε⟩ Empty.elim ((t a _).1 m), fun k c _ m => k ((t a c).2 m)⟩⟩

theorem IsUniformlyDefinable.decide_prop {P : A → Prop}
    (h : IsUniformlyDefinable (Ω := fun _ => K) (FieldInequalityAt ε) fun a _ (_ : Empty → K) => P a) : ComputablePred P :=
  (IsUniformlyDefinable.decide (P := fun a _ => P a) h).of_eq fun _ => ⟨fun k => k Empty.elim, fun k _ => k⟩

theorem IsUniformlyDefinable.of_ringHom2 [Finite ι] (f : K →+* K') {P : A → (ι → K') → Prop}
    (h : IsUniformlyDefinable (Ω := fun _ => K') (FieldInequalityAt (f.comp ε)) fun a _ x => P a x) :
    IsUniformlyDefinable (Ω := fun _ => K) (FieldInequalityAt ε) fun a _ x => P a fun k => f (x k) := by
  obtain ⟨Q, h1, h2, h3⟩ := h.lift
  exact (h1.pull fun _ : PUnit.{2} => ⟨K, ε⟩).congr fun a i x =>
    ((h2 a).map f ε x).symm.trans (h3 a i _).symm

theorem IsUniformlyDefinable.patchState {P : ∀ (L : Type) [Field L], (AlgebraicIntegers →+* L) → Prop}
    (h : IsUniformlyDefinable AlgClosedExtension.e fun (_ : Unit) c (_ : Empty → c.Ω) => P c.Ω c.e)
    (k : P K (ε.comp (algebraMap AlgebraicIntegers AlgNumbers))) : HasREWitness id fun M : ℕ => M ≠ 0 ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (e : AlgebraicIntegers →+* L), (M : L) ≠ 0 → P L e := by
  have : CharZero K := charZero_of_injective_ringHom ε.injective
  refine HasREWitness.withTensor ((ComputableAlg.rePred_and (tailComplementSum.pred_eq Computable.id (.const 0)).not.to_re
    (((IsUniformlyComputable2.exists_aux_bound_of_ack_estimates Computable.id).eq IsUniformlyComputable2.zero28).negation.imp_of_const (h.comp (.const ()))).valid).of_eq fun M =>
      and_congr_right' ⟨fun m L _ _ e => m ⟨L, e⟩ Empty.elim, fun m c _ => m c.Ω c.e⟩) ?_
  have : @Algebra.IsAlgebraic ℤ AlgebraicIntegers _ _ (Ring.toIntAlgebra _) :=
    ⟨fun x => (integralClosure.isIntegral x).isAlgebraic⟩
  exact IsConstructiblePredicate2.patchState (IsUniformlyDefinable.def (P := fun _ L _ e _ => P L e) h ())
    (ε.injective.comp Subtype.val_injective) k

theorem IsComputablyDefinable2.exists_galois_stable_witness [Finite ι] {Z : (ι → K) → Prop} (h : IsComputablyDefinable2 ε Z) : HasREWitness id fun X : List AlgNumbers =>
    ∀ σ : RingAut K, (∀ x ∈ X, σ (ε x) = ε x) → ∀ y, Z y → Z fun k => σ (y k) := by
  obtain ⟨n, l, hn⟩ := exists_index_list_of_finite ι
  obtain ⟨φ, -, h⟩ := h n
  refine HasREWitness.val ((List.range ((φ ()).centeredMatrixOfCode + 1)).map genSeq) fun σ k y m => ?_
  have a := h () ⟨⟩ fun i => (l.getD i none).elim 0 y
  have b := h () ⟨⟩ fun i => σ ((l.getD i none).elim 0 y)
  simp only [hn, Option.elim_some] at a b
  refine b.2 ((Completeness2.formula_eval_congr_le_code _ fun i hi => ?_).1
    (((constructible_formula (φ ())).map (σ : K →+* K) (Int.castRingHom K) _).2 (a.1 m)))
  simp only [assignment2]
  split_ifs
  · rfl
  · exact k _ (List.mem_map_of_mem (List.mem_range.2 (by omega)))

end Computable2
