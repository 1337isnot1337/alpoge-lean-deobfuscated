/- Reading edition
Collects algebraic identities for the zero-one indicator of a proposition, including
products, sums over unique witnesses and product reindexings, and defines sign-valued
elements closed under multiplication and conditionals.
-/

module

public import P.Auxiliary.L.LaurentPolynomialGadgetBasics
public import Q.AdditionalResults.T.TranslationCentralizersAndBinaryLifts
public import Q.AdditionalResults.B.BinaryDecodingAndResidueCounts

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
noncomputable section
variable {K X V W ι α : Type} [CommRing K]

def indicator2 (p : Prop) : K := if p then 1 else 0
lemma indicator_eq_one_eq_self (p : Prop) [Decidable p] : (indicator2 p : K) = if p then 1 else 0 := by
  unfold indicator2; congr
@[simp] lemma boolIndicator_true : (indicator2 True : K) = 1 := by simp [indicator2]
@[simp] lemma boolIndicator_false : (indicator2 False : K) = 0 := by simp [indicator2]
lemma indicator_mul (p q : Prop) : (indicator2 p * indicator2 q : K) = indicator2 (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma bool_indicator_of_false {p : Prop} (h : ¬ p) : (indicator2 p : K) = 0 := by simp [h]
lemma bool_indicator_of_true {p : Prop} (h : p) : (indicator2 p : K) = 1 := by simp [h]
lemma bool_indicator_congr {p q : Prop} (h : p ↔ q) : (indicator2 p : K) = indicator2 q := by rw [propext h]
lemma of_indicator_ne_zero {p : Prop} (h : (indicator2 p : K) ≠ 0) : p := by by_contra hp; simp [hp] at h
variable [Fintype X] [Fintype V] [Fintype W]
lemma prod_boolIndicator (p : X → Prop) : (∏ i, indicator2 (p i) : K) = indicator2 (∀ i, p i) := by
  simp only [indicator_eq_one_eq_self, prod_boole]; congr 1; simp
@[simp] lemma sum_indicator_eq_mul (a : X) (f : X → K) : ∑ i, indicator2 (a = i) * f i = f a := by simp [indicator_eq_one_eq_self]
@[simp] lemma sum_indicator_eq_mul_right (a : X) (f : X → K) : ∑ i, indicator2 (i = a) * f i = f a := by simp [indicator_eq_one_eq_self]
lemma sum_indicator_unique [Fintype α] {Q : α → Prop} {p : Prop} (h1 : ∀ a, Q a → p)
    (h2 : p → ∃! a, Q a) : ∑ a, (indicator2 (Q a) : K) = indicator2 p := by
  by_cases hp : p
  · obtain ⟨a, ha, hu⟩ := h2 hp
    rw [Fintype.sum_eq_single a fun b hb => by simp [mt (hu b) hb]]; simp [*]
  · simp [hp, fun a => mt (h1 a) hp]
lemma sum_prod_pi {X : V → Type} [∀ v, Fintype (X v)] (F : ∀ v, X v → K) :
    ∑ y : ∀ v, X v, ∏ v, F v (y v) = ∏ v, ∑ y, F v y := (Fintype.prod_sum F).symm
lemma sum_prod_sigma {U : ι → Type} [Fintype ι] [∀ i, Fintype (U i)] (F : ∀ i, (U i → W) → K) :
    ∑ u : (Σ i, U i) → W, ∏ i, F i (fun j => u ⟨i, j⟩) = ∏ i, ∑ u, F i u := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => W) _ _ fun _ => rfl
lemma sum_sum_type_fun {U U' : Type} [Fintype U] [Fintype U'] (F : (U ⊕ U' → W) → K) :
    ∑ u, F u = ∑ u, ∑ v, F (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ W).symm _ _ fun _ => rfl).symm
lemma sum_indicator_injective_extend {Y A : Type} [Fintype Y] [Fintype A] (d : A) (pl : X → Y) (hp : pl.Injective)
    (F : (X → A) → K) :
    ∑ a : Y → A, indicator2 (∀ y, (¬ ∃ x, pl x = y) → a y = d) * F (fun x => a (pl x)) = ∑ a, F a := by
  refine (Fintype.sum_of_injective (fun a => Function.extend pl a fun _ => d) (fun a b h => ?_)
    _ _ (fun a ha => ?_) fun a => ?_).symm
  · ext x; simpa [hp.extend_apply] using congrFun h (pl x)
  · by_contra hNonzero
    refine ha ⟨fun x => a (pl x), funext fun y => ?_⟩
    by_cases hy : ∃ x, pl x = y
    · obtain ⟨x, rfl⟩ := hy; exact hp.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hy).trans (of_indicator_ne_zero (left_ne_zero_of_mul hNonzero) y hy).symm
  · rw [bool_indicator_congr (iff_true_intro fun y hy => Function.extend_apply' _ _ _ hy)]
    simp [hp.extend_apply]
lemma sum_curry_prod {S Λ : Type} [Fintype S] [Fintype Λ] (F : (X → S × Λ → W) → K) :
    ∑ a, F a = ∑ a : X × S → Λ → W, F fun x l => a (x, l.1) l.2 :=
  Fintype.sum_equiv ⟨fun a y l => a y.1 (y.2, l), fun a x l => a (x, l.1) l.2, fun _ => rfl,
    fun _ => rfl⟩ _ _ fun _ => rfl
lemma sum_uncurry {A B : Type} [Fintype A] [Fintype B] (f : (A → B → V) → K) :
    ∑ u : A × B → V, f (fun a b => u (a, b)) = ∑ u, f u := (Equiv.curry A B V).sum_comp f

def IsSign (w : K) : Prop := ∃ s : SignType, w = s
lemma IsSign.indicator2 (p : Prop) : IsSign (indicator2 p : K) := by
  by_cases h : p
  exacts [⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩]
lemma IsSign.one2 : IsSign (1 : K) := ⟨1, by simp⟩
lemma IsSign.topPath : IsSign (0 : K) := ⟨0, by simp⟩
lemma IsSign.neg_one2 : IsSign (-1 : K) := ⟨-1, by simp⟩
lemma IsSign.coe (s : SignType) : IsSign (s : K) := ⟨s, rfl⟩
lemma IsSign.mul {a b : K} (h : IsSign a) (h' : IsSign b) : IsSign (a * b) :=
  let ⟨s, e⟩ := h; let ⟨t, e'⟩ := h'; ⟨s * t, by simp [e, e']⟩
lemma IsSign.abelianProd {f : X → K} (h : ∀ i, IsSign (f i)) : IsSign (∏ i, f i) :=
  Finset.prod_induction _ _ (fun _ _ => IsSign.mul) IsSign.one2 fun i _ => h i
lemma IsSign.ite_guard {p : Prop} {_ : Decidable p} {a b : K} (h : IsSign a) (h' : IsSign b) : IsSign (if p then a else b) := by
  split_ifs <;> assumption
macro "solve_witt_identities" : tactic => `(tactic| (intros; repeat' first
  | exact IsSign.indicator2 _ | exact IsSign.one2 | exact IsSign.topPath | exact IsSign.neg_one2 | exact IsSign.coe _ | assumption
  | apply IsSign.ite_guard | apply IsSign.mul))
end
end AuxiliaryTheory.SignedSumProduct
