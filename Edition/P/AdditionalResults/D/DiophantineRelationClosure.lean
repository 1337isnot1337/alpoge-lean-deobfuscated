/- Reading edition
Proves that uniformly definable p-adic relations are closed under negation, conjunction,
reindexing, bounded existential quantification and finite conjunctions, and yield
computable predicates under an effective embedding.
-/

import P.AdditionalResults.C.ComputableAlgebraicOperations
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
import P.AdditionalResults.D.DefinableTermsOverPadics

namespace AbelianVarietyArithmetic

variable {A : Type} [Primcodable A] {P Q : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop}

def coordinate4 {Ω : Type} (w : List Ω) (v : ℕ → Ω) (i : ℕ) : Ω := w.getD i (v (i - w.length))

theorem mapList_nil {Ω : Type} (v : ℕ → Ω) : coordinate4 [] v = v := by
  funext i; simp [coordinate4]

theorem mapList_cons {Ω : Type} (x : Ω) (w : List Ω) (v : ℕ → Ω) :
    coordinate4 (x :: w) v = fun i => Nat.casesOn i x (coordinate4 w v) := by
  funext i; cases i <;> simp [coordinate4]

theorem prependVals_of_lt {Ω : Type} {w : List Ω} (v : ℕ → Ω) {i : ℕ} (h : i < w.length) :
    coordinate4 w v i = w[i] := by
  simp [coordinate4, h]

theorem prepend_apply_length_add {Ω : Type} {w : List Ω} {n : ℕ} (h : w.length = n) (v : ℕ → Ω) (i : ℕ) :
    coordinate4 w v (n + i) = v i := by
  subst h; simp [coordinate4]

theorem ComputablyDefinable.of_iff (h : ComputablyDefinable P) (e : ∀ a p [Fact p.Prime] v, P a p v ↔ Q a p v) :
    ComputablyDefinable Q := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem ComputablyDefinable.not2 (h : ComputablyDefinable P) : ComputablyDefinable fun a p _ v => ¬ P a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), tailComplementSum.nat_pair (Computable.const 3) hφ,
    fun a p _ v => by simp only [h, ValuedFieldFormula.realizePadic]⟩

theorem ComputablyDefinable.conj2 (h : ComputablyDefinable P) (h' : ComputablyDefinable Q) :
    ComputablyDefinable fun a p _ v => P a p v ∧ Q a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), tailComplementSum.nat_pair (Computable.const 4) (tailComplementSum.nat_pair hφ hψ),
    fun a p _ v => by simp only [h, h', ValuedFieldFormula.realizePadic]⟩

theorem ComputablyDefinable.comp {B : Type} [Primcodable B] (h : ComputablyDefinable P) {g : B → A}
    (hg : Computable g) {l : B → List ℕ} (hl : Computable l) :
    ComputablyDefinable fun b p _ v => P (g b) p fun i => v ((l b).getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => .reindex2 (l b) (φ (g b)),
    tailComplementSum.nat_pair (Computable.const 6) (tailComplementSum.nat_pair (tailComplementSum.encode2 hl) (hφ.comp hg)),
    fun a p _ v => by simp only [h, ValuedFieldFormula.realizePadic]⟩

theorem ComputablyDefinable.index {B : Type} [Primcodable B] (h : ComputablyDefinable P) {g : B → A}
    (hg : Computable g) : ComputablyDefinable fun b p _ v => P (g b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => φ (g b), hφ.comp hg, fun a p _ v => h _ p v⟩

theorem ComputablyDefinable.const {q : A → Prop} (hq : ComputablePred q) :
    ComputablyDefinable fun a _ _ _ => q a := by
  classical
  exact ((IsTermDefinable.ite_guard hq IsTermDefinable.computable_zero IsTermDefinable.one2).eq IsTermDefinable.computable_zero).of_iff fun a p _ v => by
    by_cases h : q a <;> simp [h]

theorem iterate_ex_sat_iff (p : ℕ) [Fact p.Prime] (n : ℕ) (φ : ValuedFieldFormula) (v : ℕ → PadicAlgCl p) :
    (ValuedFieldFormula.ex^[n] φ).realizePadic p v ↔ ∃ w : List (PadicAlgCl p), w.length = n ∧ φ.realizePadic p (coordinate4 w v) := by
  induction n generalizing φ with
  | zero => simp [mapList_nil]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [mapList_cons]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [mapList_cons] at hx⟩

theorem ComputablyDefinable.exists_list (h : ComputablyDefinable P) {n : A → ℕ} (hn : Computable n) :
    ComputablyDefinable fun a p _ v => ∃ w : List (PadicAlgCl p), w.length = n a ∧ P a p (coordinate4 w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => ValuedFieldFormula.ex^[n a] (φ a), (tailComplementSum.iterate (h := fun _ c => Nat.pair 5 c)
    (tailComplementSum.nat_pair (Computable.const 5) Computable.snd) hn hφ).of_eq fun a => ?_,
    fun a p _ v => by simp only [h, iterate_ex_sat_iff]⟩
  beta_reduce
  induction n a with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, ValuedFieldFormula.centeredMatrixOfCode]

theorem ComputablyDefinable.forall_mem_list2 {B : Type} [Primcodable B]
    {R : A × B → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop} (h : ComputablyDefinable R)
    {l : A → List B} (hl : Computable l) :
    ComputablyDefinable fun a p _ v => ∀ b ∈ l a, R (a, b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (tailComplementSum.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).centeredMatrixOfCode s))
      (s := fun _ => (ValuedFieldFormula.eq (.nat 0) (.nat 0)).centeredMatrixOfCode)
      (tailComplementSum.nat_pair (Computable.const 4) (tailComplementSum.nat_pair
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

theorem ComputablyDefinable.computablePred_eval [Primcodable AlgNumbers] {e : PadicEmbeddings} (he : EffectiveEmbedding e) (h : ComputablyDefinable P) :
    ComputablePred fun x : A × ℕ × List AlgNumbers =>
      ∃ _ : Fact x.2.1.Prime, P x.1 x.2.1 fun i => e x.2.1 (x.2.2.getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine (tailComplementSum.pred_comp he.sat (g := fun x : A × ℕ × List AlgNumbers => ((x.2.1, (φ x.1).centeredMatrixOfCode), x.2.2))
    (((tailComplementSum.toPaired Computable.snd).pair (hφ.comp Computable.fst)).pair (tailComplementSum.snd Computable.snd))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h _ _ _).2 (ValuedFieldFormula.code_injective e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h _ _ _).1 hs⟩

end AbelianVarietyArithmetic
