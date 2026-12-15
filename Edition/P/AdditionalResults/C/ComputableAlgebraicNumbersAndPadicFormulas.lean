/- Reading edition
Encodes field terms and p-adic formulas over algebraic numbers, defines effective
presentations with computable arithmetic, conjugacy and satisfaction, and proves closure
of computable operations plus stability of bounded-height algebraic sets.
-/

import P.AdditionalResults.R.RecursiveEnumerabilityClosureAndListTuples

namespace Computable2

open Height Polynomial

section
variable {Ω : Type} [Field Ω]

def Invariant2 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end

abbrev AlgNumbers := AlgebraicClosure ℚ

abbrev ComplexSubfield := IntermediateField ℚ AlgNumbers

noncomputable abbrev absoluteGaloisGroup (k : ComplexSubfield) := Invariant2 (k : Set AlgNumbers)

def ActsByResiduePower {p : ℕ} [Fact p.Prime] (e : AlgNumbers →+* PadicAlgCl p) (q : ℕ) (g : RingAut AlgNumbers) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

inductive FieldTerm
  | var (i : ℕ)
  | nat (n : ℕ)
  | add (a b : FieldTerm)
  | mul (a b : FieldTerm)
  | neg (a : FieldTerm)
  | inv (a : FieldTerm)

inductive ValuedFieldFormula
  | eq (a b : FieldTerm)
  | base (a : FieldTerm)
  | int (a : FieldTerm)
  | not (φ : ValuedFieldFormula)
  | and (φ ψ : ValuedFieldFormula)
  | ex (φ : ValuedFieldFormula)
  | reindex2 (l : List ℕ) (φ : ValuedFieldFormula)

def FieldTerm.centeredMatrixOfCode : FieldTerm → ℕ
  | var i => Nat.pair 0 i
  | nat n => Nat.pair 1 n
  | add a b => Nat.pair 2 (Nat.pair a.centeredMatrixOfCode b.centeredMatrixOfCode)
  | mul a b => Nat.pair 3 (Nat.pair a.centeredMatrixOfCode b.centeredMatrixOfCode)
  | neg a => Nat.pair 4 a.centeredMatrixOfCode
  | inv a => Nat.pair 5 a.centeredMatrixOfCode

def ValuedFieldFormula.centeredMatrixOfCode : ValuedFieldFormula → ℕ
  | eq a b => Nat.pair 0 (Nat.pair a.centeredMatrixOfCode b.centeredMatrixOfCode)
  | base a => Nat.pair 1 a.centeredMatrixOfCode
  | int a => Nat.pair 2 a.centeredMatrixOfCode
  | not φ => Nat.pair 3 φ.centeredMatrixOfCode
  | and φ ψ => Nat.pair 4 (Nat.pair φ.centeredMatrixOfCode ψ.centeredMatrixOfCode)
  | ex φ => Nat.pair 5 φ.centeredMatrixOfCode
  | reindex2 l φ => Nat.pair 6 (Nat.pair (Encodable.encode l) φ.centeredMatrixOfCode)

def FieldTerm.eval {Ω : Type} [Field Ω] (v : ℕ → Ω) : FieldTerm → Ω
  | var i => v i
  | nat n => n
  | add a b => a.eval v + b.eval v
  | mul a b => a.eval v * b.eval v
  | neg a => -a.eval v
  | inv a => (a.eval v)⁻¹

def ValuedFieldFormula.realizePadic (p : ℕ) [Fact p.Prime] : ValuedFieldFormula → (ℕ → PadicAlgCl p) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | int a, v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | not φ, v => ¬ φ.realizePadic p v
  | and φ ψ, v => φ.realizePadic p v ∧ ψ.realizePadic p v
  | ex φ, v => ∃ x, φ.realizePadic p fun i => Nat.casesOn i x v
  | reindex2 l φ, v => φ.realizePadic p fun i => v (l.getD i 0)

abbrev PadicEmbeddings := ∀ (p : ℕ) [Fact p.Prime], AlgNumbers →+* PadicAlgCl p

structure Vojta [Primcodable AlgNumbers] (e : PadicEmbeddings) : Prop where
  add : Computable₂ fun a b : AlgNumbers => a + b
  mul : Computable₂ fun a b : AlgNumbers => a * b
  conj : ComputablePred fun x : List AlgNumbers × List AlgNumbers => ∃ g : RingAut AlgNumbers, x.1.map g = x.2
  sat : ComputablePred fun x : (ℕ × ℕ) × List AlgNumbers => ∃ (_ : Fact x.1.1.Prime) (φ : ValuedFieldFormula),
    φ.centeredMatrixOfCode = x.1.2 ∧ φ.realizePadic x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def boundedAlgebraics2 (b : ℕ) : Set AlgNumbers :=
  {z | ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ b ∧ (∀ i, (g.coeff i).natAbs ≤ b) ∧ aeval z g = 0}

noncomputable abbrev gen (α : AlgNumbers) : ComplexSubfield := IntermediateField.adjoin ℚ {α}

instance (α : AlgNumbers) : NumberField (gen α) where
  to_finiteDimensional :=
    IntermediateField.adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral

def IsPadicDefinable {A : Type} [Primcodable A]
    (P : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop) : Prop :=
  ∃ φ : A → ValuedFieldFormula, Computable (fun a => (φ a).centeredMatrixOfCode) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), P a p v ↔ (φ a).realizePadic p v

end Computable2

namespace Computable2.tailComplementSum

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem exists_computable_choice {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    (h : ∀ a, ∃ b, r a b) : ∃ f : α → β, Computable f ∧ ∀ a, r a (f a) := by
  classical
  let P : α → ℕ → Prop := fun a n => ∃ b ∈ (Encodable.decode n : Option β).toList, r a b
  have hP : ComputablePred fun x : α × ℕ => P x.1 x.2 :=
    pred_exists_mem_list (r := fun (x : α × ℕ) b => r x.1 b) (pred_comp hr (g := fun y : (α × ℕ) × β => (y.1.1, y.2))
      (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, P a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, b, by simp, hb⟩
  choose f h1 h2 using fun a => Nat.find_spec (ex a)
  refine ⟨f, Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hP ex)).of_eq fun a => ?_), h2⟩
  simpa using h1 a

class ComputableArith [Primcodable AlgNumbers] : Prop where
  add : Computable₂ fun a b : AlgNumbers => a + b
  mul : Computable₂ fun a b : AlgNumbers => a * b

variable [Primcodable AlgNumbers]

theorem _root_.Computable2.Vojta.toComputableOps {e : PadicEmbeddings} (he : Vojta e) : ComputableArith := ⟨he.add, he.mul⟩

variable [ComputableArith] {f g : α → AlgNumbers}

@[fun_prop] theorem computable_add7 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  ComputableArith.add.comp hf hg

@[fun_prop] theorem computable_mul9 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  ComputableArith.mul.comp hf hg

@[fun_prop] theorem computable_neg (hf : Computable f) : Computable fun a => -f a :=
  (computable_mul9 (const (-1)) hf).of_eq fun _ => by simp

@[fun_prop] theorem computable_sub6 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  (computable_add7 hf (computable_neg hg)).of_eq fun _ => by ring

@[fun_prop] theorem computable_inv (hf : Computable f) : Computable fun a => (f a)⁻¹ := by
  obtain ⟨i, h1, h2⟩ := exists_computable_choice (r := fun a b : AlgNumbers => a * b = 1 ∨ a = 0 ∧ b = 0)
    (pred_or (pred_eq (by fun_prop) (by fun_prop))
      (pred_and (pred_eq (by fun_prop) (by fun_prop)) (pred_eq (by fun_prop) (by fun_prop))))
    fun a => ⟨a⁻¹, by by_cases h : a = 0 <;> simp [h]⟩
  refine (h1.comp hf).of_eq fun a => ?_
  rcases h2 (f a) with h | h
  · exact eq_inv_of_mul_eq_one_right h
  · rw [h.2, h.1, inv_zero]

@[fun_prop] theorem computable_div2 (hf : Computable f) (hg : Computable g) : Computable fun a => f a / g a :=
  (computable_mul9 hf (computable_inv hg)).of_eq fun _ => (div_eq_mul_inv _ _).symm

@[fun_prop] theorem computable_pow7 (hf : Computable f) {n : α → ℕ} (hn : Computable n) :
    Computable fun a => f a ^ n a :=
  (iterate (h := fun a x => f a * x) (by fun_prop) hn (const 1)).of_eq fun a => by simp

@[fun_prop] theorem computable_natCast {n : α → ℕ} (hn : Computable n) : Computable fun a => (n a : AlgNumbers) :=
  (iterate (h := fun _ (x : AlgNumbers) => 1 + x) (by fun_prop) hn (const 0)).of_eq fun a => by simp

@[fun_prop] theorem computable_intCast {n : α → ℤ} (hn : Computable n) : Computable fun a => (n a : AlgNumbers) :=
  (computable_sub6 (computable_natCast (computable_toNat hn)) (computable_natCast (computable_toNat (computable_int_neg2 hn)))).of_eq fun a => by
    have := congrArg (Int.cast : ℤ → AlgNumbers) (Int.toNat_sub_toNat_neg (n a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

@[fun_prop] theorem computable_list_sum2 {l : α → List AlgNumbers} (hl : Computable l) : Computable fun a => (l a).sum :=
  (foldr hl (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

@[fun_prop] theorem computable_list_prod2 {l : α → List AlgNumbers} (hl : Computable l) : Computable fun a => (l a).prod :=
  (foldr hl (h := fun _ b s => b * s) (s := fun _ => 1) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

open Classical in
noncomputable def assocLookup (elems3 ws : List AlgNumbers) (z : AlgNumbers) : AlgNumbers := ws.getD (elems3.idxOf z) 0

omit [ComputableArith] in
@[fun_prop] theorem computable_keyedLookup {elems3 ws : α → List AlgNumbers} (hz : Computable elems3) (hw : Computable ws)
    (hf : Computable f) : Computable fun a => assocLookup (elems3 a) (ws a) (f a) := by
  classical
  exact list_get_default hw (by convert computable_idxOf hz hf) (const 0)

omit [Primcodable AlgNumbers] [ComputableArith] in
theorem keyedLookup_map_eq {elems3 : List AlgNumbers} (σ : AlgNumbers → AlgNumbers) {z : AlgNumbers} (h : z ∈ elems3) :
    assocLookup elems3 (elems3.map σ) z = σ z := by
  classical
  have := List.idxOf_lt_length_iff.2 h
  unfold assocLookup
  rw [List.getD_eq_getElem _ _ (by simpa using this)]
  simp

omit [Primcodable AlgNumbers] [ComputableArith] in
theorem exists_complex_aut_of_embeddings {p : ℕ} [Fact p.Prime] (e e' : AlgNumbers →+* PadicAlgCl p) :
    ∃ σ : RingAut AlgNumbers, e' = e.comp (σ : AlgNumbers →+* AlgNumbers) := by
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  let _ : Algebra AlgNumbers (PadicAlgCl p) := e.toAlgebra
  have : IsScalarTower ℚ AlgNumbers (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : AlgNumbers →ₐ[ℚ] PadicAlgCl p := e'.toRatAlgHom
  exact ⟨(φ.restrictNormal' AlgNumbers).toRingEquiv, RingHom.ext fun z =>
    (φ.restrictNormal_commutes AlgNumbers z).symm⟩

omit [Primcodable AlgNumbers] [ComputableArith] in
theorem mem_fixingGroup_gen_iff {α : AlgNumbers} {g : RingAut AlgNumbers} : g ∈ absoluteGaloisGroup (gen α) ↔ g α = α := by
  refine ⟨fun h => h α (IntermediateField.mem_adjoin_simple_self ℚ α), fun h z hz => ?_⟩
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx, h]
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

omit [Primcodable AlgNumbers] [ComputableArith] in
theorem shortAlgebraic_mono {a b : ℕ} (h : a ≤ b) : boundedAlgebraics2 a ⊆ boundedAlgebraics2 b :=
  fun _ ⟨g, h0, h1, h2, h3⟩ => ⟨g, h0, h1.trans h, fun i => (h2 i).trans h, h3⟩

omit [Primcodable AlgNumbers] [ComputableArith] in
theorem shortAlgebraic_galois_stable {b : ℕ} {z : AlgNumbers} (σ : RingAut AlgNumbers) (h : z ∈ boundedAlgebraics2 b) : σ z ∈ boundedAlgebraics2 b := by
  obtain ⟨g, h0, h1, h2, h3⟩ := h
  refine ⟨g, h0, h1, h2, ?_⟩
  have := Polynomial.hom_eval₂ g (algebraMap ℤ AlgNumbers) (σ : AlgNumbers →+* AlgNumbers) z
  rw [← Polynomial.aeval_def, h3, map_zero, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ AlgNumbers)]
    at this
  exact this.symm

omit [Primcodable AlgNumbers] [ComputableArith] in
theorem padic_minpoly_degree_le {b p : ℕ} [Fact p.Prime] (e : AlgNumbers →+* PadicAlgCl p) {z : AlgNumbers}
    (h : z ∈ boundedAlgebraics2 b) : (minpoly ℚ_[p] (e z)).natDegree ≤ b := by
  obtain ⟨g, h0, h1, -, h3⟩ := h
  have h4 : g.map (algebraMap ℤ ℚ_[p]) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ_[p]).injective_int).2 h0
  have h5 : Polynomial.aeval (e z) (g.map (algebraMap ℤ ℚ_[p])) = 0 := by
    have := Polynomial.hom_eval₂ g (algebraMap ℤ AlgNumbers) e z
    rw [← Polynomial.aeval_def, h3, map_zero] at this
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, this]
    congr 1
    exact RingHom.ext_int _ _
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ h5) h4).trans
    (Polynomial.natDegree_map_le.trans h1)

end Computable2.tailComplementSum

namespace Computable2

def PadicSentencesDecidable : Prop :=
  ComputablePred fun x : ℕ × ℕ => ∃ (_ : Fact x.1.Prime) (φ : ValuedFieldFormula),
    φ.centeredMatrixOfCode = x.2 ∧ φ.realizePadic x.1 fun _ => 0

def ConjugacyDecidable [Primcodable AlgNumbers] : Prop :=
  ComputablePred fun x : List AlgNumbers × List AlgNumbers => ∃ g : RingAut AlgNumbers, x.1.map g = x.2

def PadicFormulasDecidable [Primcodable AlgNumbers] (e : PadicEmbeddings) : Prop :=
  ComputablePred fun x : (ℕ × ℕ) × List AlgNumbers => ∃ (_ : Fact x.1.1.Prime) (φ : ValuedFieldFormula),
    φ.centeredMatrixOfCode = x.1.2 ∧ φ.realizePadic x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def FrobeniusConjugacyDecidable [Primcodable AlgNumbers] (e : PadicEmbeddings) : Prop :=
  ComputablePred fun x : (ℕ × ℕ) × List AlgNumbers × List AlgNumbers => ∃ (_ : Fact x.1.1.Prime)
    (g : RingAut AlgNumbers), ActsByResiduePower (e x.1.1) x.1.2 g ∧ x.2.1.map g = x.2.2

end Computable2

namespace Computable2

open Polynomial

def ValuedFieldFormula.realize3 {Ω : Type} [Field Ω] (P O : Set Ω) : ValuedFieldFormula → (ℕ → Ω) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => a.eval v ∈ P
  | int a, v => a.eval v ∈ O
  | not φ, v => ¬ φ.realize3 P O v
  | and φ ψ, v => φ.realize3 P O v ∧ ψ.realize3 P O v
  | ex φ, v => ∃ x, φ.realize3 P O fun i => Nat.casesOn i x v
  | reindex2 l φ, v => φ.realize3 P O fun i => v (l.getD i 0)

section
variable {K K' : Type} [Field K] [Field K']

structure PadicValuationAxioms (p : ℕ) (O : ValuationSubring K) : Prop where
  char : CharZero K
  proper : (p : K)⁻¹ ∉ O
  residue : ∀ x ∈ O, ∃ a : ℕ, a < p ∧ ∃ y ∈ O, x = (a : K) + p * y
  group : ∀ n : ℕ, ∀ x : K, ∃ i ≤ n, ∃ y : K,
    O.valuation x = O.valuation ((p : K) ^ i * y ^ (n + 1))
  root : ∀ f : K[X], (∀ i, f.coeff i ∈ O) → O.valuation (f.coeff 0) < 1 →
    O.valuation (f.coeff 1) = 1 → ∃ b, O.valuation b < 1 ∧ f.eval b = 0

def IsCountablySaturated (O : ValuationSubring K) : Prop :=
  ∀ (g h : ℕ → K[X]) (n : ℕ → ℕ) (c : ℕ → K),
    (∀ m, ∃ x, ∀ i < m, O.valuation ((g i).eval x) < O.valuation ((h i).eval x) ∧
      ∃ y, y ^ n i = c i * x) →
    ∃ x, ∀ i, O.valuation ((g i).eval x) < O.valuation ((h i).eval x) ∧ ∃ y, y ^ n i = c i * x

structure PreservesValuationAndPowers (O : ValuationSubring K) (O' : ValuationSubring K') {k : Type} [Field k]
    (f : k →+* K) (f' : k →+* K') : Prop where
  int : ∀ x, f x ∈ O ↔ f' x ∈ O'
  pow : ∀ (n : ℕ) x, (∃ y, y ^ n = f x) ↔ ∃ y, y ^ n = f' x

end

variable {Ω : Type} [Field Ω]

def IsPadicValuedModel (p : ℕ) (P O : Set Ω) : Prop :=
  IsAlgClosed Ω ∧ ∃ (P' : Subfield Ω) (O' : ValuationSubring P'),
    P = P' ∧ O = Subtype.val '' (O' : Set P') ∧ PadicValuationAxioms p O'

def IsSaturatedPadicModel (p : ℕ) (P O : Set Ω) : Prop :=
  IsAlgClosed Ω ∧ ∃ (P' : Subfield Ω) (O' : ValuationSubring P'),
    P = P' ∧ O = Subtype.val '' (O' : Set P') ∧ PadicValuationAxioms p O' ∧ IsCountablySaturated O' ∧
      ∀ a : ℕ → Ω, ∃ x : Ω, Transcendental (Subfield.closure (P ∪ Set.range a)) x

end Computable2

namespace Computable2.ComputableAlg

open tailComplementSum

macro "show_map_computable" : tactic => `(tactic| repeat' first
  | (with_reducible show Computable _); fun_prop
  | with_reducible first
    | assumption
    | refine pred_and ?_ ?_ | refine pred_or ?_ ?_ | refine computablePred_iff ?_ ?_ | refine pred_forall_mem_list ?_ ?_
    | refine pred_exists_mem_list ?_ ?_ | refine ComputablePred.not ?_ | refine pred_imp ?_ ?_ | refine pred_list_mem ?_ ?_
    | refine computablePred_nat_le ?_ ?_ | refine pred_nat_lt ?_ ?_ | refine pred_nat_dvd ?_ ?_ | refine computablePred_int_dvd ?_ ?_
    | refine pred_nat_prime ?_ | refine pred_eq ?_ ?_ | refine computablePred_forall_finite fun _ => ?_)

end Computable2.ComputableAlg
