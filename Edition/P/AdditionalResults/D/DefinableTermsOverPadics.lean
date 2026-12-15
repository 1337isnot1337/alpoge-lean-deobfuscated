/- Reading edition
Defines uniformly computable term-definable functions into p-adic algebraic closures and
shows closure under constants, variables, multiplication, conditionals, list sums and
products, with equality giving definable relations.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.A.AnalyticThetaArithmeticModel
import P.AdditionalResults.P.PadicFieldFormulaSyntax
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules

namespace AbelianVarietyArithmetic

abbrev PadicRel (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop

abbrev PadicFunctionFamily (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → PadicAlgCl p

theorem FieldTerm.code_injective : ∀ {a b : FieldTerm}, a.centeredMatrixOfCode = b.centeredMatrixOfCode → a = b := by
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

theorem ValuedFieldFormula.code_injective : ∀ {a b : ValuedFieldFormula}, a.centeredMatrixOfCode = b.centeredMatrixOfCode → a = b := by
  intro a
  induction a with
  | eq a a' =>
    intro b h; cases b <;> simp [ValuedFieldFormula.centeredMatrixOfCode] at h
    rw [FieldTerm.code_injective h.1, FieldTerm.code_injective h.2]
  | base a =>
    intro b h; cases b <;> simp [ValuedFieldFormula.centeredMatrixOfCode] at h
    rw [FieldTerm.code_injective h]
  | int a =>
    intro b h; cases b <;> simp [ValuedFieldFormula.centeredMatrixOfCode] at h
    rw [FieldTerm.code_injective h]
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

def IsTermDefinable (F : PadicFunctionFamily A) : Prop :=
  ∃ t : A → FieldTerm, Computable (fun a => (t a).centeredMatrixOfCode) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), F a p v = (t a).eval v

namespace IsTermDefinable

variable {F G : PadicFunctionFamily A}

theorem congr2 (h : IsTermDefinable F) (e : ∀ a p [Fact p.Prime] v, F a p v = G a p v) : IsTermDefinable G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem comp (h : IsTermDefinable F) {g : B → A} (hg : Computable g) : IsTermDefinable fun b p _ v => F (g b) p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a p _ v => h _ p v⟩

theorem coord3 {i : A → ℕ} (hi : Computable i) : IsTermDefinable fun a _ _ v => v (i a) :=
  ⟨fun a => .var (i a), tailComplementSum.nat_pair (Computable.const 0) hi, fun _ _ _ _ => rfl⟩

theorem exists_aux_bound_of_ack_estimates {i : A → ℕ} (hi : Computable i) : IsTermDefinable fun a p _ _ => (i a : PadicAlgCl p) :=
  ⟨fun a => .nat (i a), tailComplementSum.nat_pair (Computable.const 1) hi, fun _ _ _ _ => rfl⟩

theorem mul (h : IsTermDefinable F) (h' : IsTermDefinable G) : IsTermDefinable fun a p _ v => F a p v * G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), tailComplementSum.nat_pair (Computable.const 3) (tailComplementSum.nat_pair ht hs),
    fun a p _ v => by simp only [h, h', FieldTerm.eval]⟩

theorem computable_zero : IsTermDefinable fun (_ : A) p _ _ => (0 : PadicAlgCl p) :=
  (exists_aux_bound_of_ack_estimates (Computable.const 0)).congr2 fun _ _ _ _ => Nat.cast_zero

theorem one2 : IsTermDefinable fun (_ : A) p _ _ => (1 : PadicAlgCl p) :=
  (exists_aux_bound_of_ack_estimates (Computable.const 1)).congr2 fun _ _ _ _ => Nat.cast_one

theorem ite_guard {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : IsTermDefinable F) (h' : IsTermDefinable G) :
    IsTermDefinable fun a p _ v => if q a then F a p v else G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => if q a then t a else s a, (tailComplementSum.ite_guard hq ht hs).of_eq fun a => by
    beta_reduce; split_ifs <;> rfl,
    fun a p _ v => by beta_reduce; split_ifs <;> simp only [h, h']⟩

theorem list_sum {F : PadicFunctionFamily (A × B)} (h : IsTermDefinable F) {l : A → List B} (hl : Computable l) :
    IsTermDefinable fun a p _ v => ((l a).map fun b => F (a, b) p v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (tailComplementSum.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).centeredMatrixOfCode s))
      (s := fun _ => (FieldTerm.nat 0).centeredMatrixOfCode)
      (tailComplementSum.nat_pair (Computable.const 2) (tailComplementSum.nat_pair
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

theorem computable_list_prod {F : PadicFunctionFamily (A × B)} (h : IsTermDefinable F) {l : A → List B} (hl : Computable l) :
    IsTermDefinable fun a p _ v => ((l a).map fun b => F (a, b) p v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (tailComplementSum.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).centeredMatrixOfCode s))
      (s := fun _ => (FieldTerm.nat 1).centeredMatrixOfCode)
      (tailComplementSum.nat_pair (Computable.const 3) (tailComplementSum.nat_pair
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

theorem eq (h : IsTermDefinable F) (h' : IsTermDefinable G) : ComputablyDefinable fun a p _ v => F a p v = G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), tailComplementSum.nat_pair (Computable.const 0) (tailComplementSum.nat_pair ht hs),
    fun a p _ v => by simp only [h, h', ValuedFieldFormula.realizePadic]⟩

end IsTermDefinable

end AbelianVarietyArithmetic
