/- Reading edition
Bounds conditional representations of sign tables and proves closure laws for
translation-invariant representations under products, sums, coordinate substitutions, and
auxiliary summation.
-/

module

public import P.Auxiliary.R.RelationalSizeBoundCalculus
import P.Auxiliary.L.LocalRelationVariableSubstitution

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
def HasConditionalRepresentation : Prop := ∀ (ι : Type) (s : ℕ) (Φ : (ι → F) → LaurentPoly) (b : (ι → F) → F), DependsOnOneCoord b → hasSizeBound s Φ →
  hasSizeBound (10 * s) fun x => if b x = 1 then Φ x else 1
def HasTagConsistencyBound : Prop := ∀ (ι J CodeBit Kv : Type) [Fintype J] [Fintype CodeBit] [Fintype Kv] (σ : ℕ)
  (tag : (ι → F) → J → CodeBit → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, DependsOnOneCoord (tag · j k)) → (∀ j k, DependsOnOneCoord (val · j k)) →
  hasSizeBound (1000 * card J * (card CodeBit + card Kv + 1) * (σ + 1) ^ 2) fun x =>
    indicator2 (∀ j j', tag x j = tag x j' → val x j = val x j')
def HasTranslatedTagConsistencyBound : Prop := ∀ (ι J CodeBit Kv : Type) [Fintype J] [Fintype CodeBit] [Fintype Kv] (σ T : ℕ)
  (ad : Fin T → ι)
  (tag : (ι → F) → J → CodeBit → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, DependsOnOneCoord (tag · j k)) → (∀ j k, DependsOnOneCoord (val · j k)) → ∃ Θ : (BinaryVector T → ι → F) → LaurentPoly,
  hasTranslationInvariantSize (1000 * card J * (card CodeBit + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧
    ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = indicator2 (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def HasActiveSelectionBound : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, DependsOnOneCoord (act · j)) → (∀ j k, DependsOnOneCoord (val · j k)) → (∀ j k, DependsOnOneCoord (out · j k)) →
  hasSizeBound (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    indicator2 (∀ i : Fin n, out x i = valueAtRank (act x · = 1) (val x) i)
def HasUniversalTranslatedEvaluator : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (BinaryVector T → D ⊕ P → F) → LaurentPoly),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧
    hasTranslationInvariantSize (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (BinaryVector T × P → F) → LaurentPoly, hasPlainSizeBound (s * 2 ^ T) Φ → ∃ d : BinaryVector T → D → F,
      ∀ x : BinaryVector T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure TranslatedRepresentationLaws : Prop where
  mono : ∀ {T ι s s'} {Θ : (BinaryVector T → ι → F) → LaurentPoly}, hasTranslationInvariantSize s Θ → s ≤ s' → hasTranslationInvariantSize s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → LaurentPoly}, hasSizeBound s Φ → hasTranslationInvariantSize s fun x : BinaryVector T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ thetaPrime2 : (BinaryVector T → ι → F) → LaurentPoly}, hasTranslationInvariantSize s Θ → hasTranslationInvariantSize s' thetaPrime2 →
    hasTranslationInvariantSize (s + s') fun x => Θ x * thetaPrime2 x
  add : ∀ {T ι s s'} {Θ thetaPrime2 : (BinaryVector T → ι → F) → LaurentPoly}, hasTranslationInvariantSize s Θ → hasTranslationInvariantSize s' thetaPrime2 →
    hasTranslationInvariantSize (10 * (s + s') + T + 1) fun x => Θ x + thetaPrime2 x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (BinaryVector T → ι ⊕ B → F) → LaurentPoly}, hasTranslationInvariantSize s Θ →
    hasTranslationInvariantSize (card B + s) fun x => ∑ b : BinaryVector T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (BinaryVector T → ι → F) → LaurentPoly} {f : (κ → F) → ι → F}, hasTranslationInvariantSize s Θ →
    (∀ i, DependsOnOneCoord (f · i)) →
    hasTranslationInvariantSize s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (BinaryVector T → ι → F) → LaurentPoly}, hasTranslationInvariantSize s Θ →
    hasSizeBound (2 ^ T * s) fun x : BinaryVector T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma representable_one : hasSizeBound s fun _ : ι → F => 1 :=
  (hasSizeBound.prod_sum_size (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 1) nofun).mono (by simp)
    fun _ => by simp

private lemma conditional_size_bound_by_cases {v o : (ι → F) → F} (hWitness : DependsOnOneCoord v) (ho : DependsOnOneCoord o) {G : F → (ι → F) → LaurentPoly}
    {t : F → ℕ} (hG : ∀ c, hasSizeBound (t c) fun y : ι ⊕ F → F =>
      if y (Sum.inr c) = 1 then G c (fun j => y (Sum.inl j)) else 1) :
    hasSizeBound (4 + ∑ c, t c) fun x => if o x = 1 then G (v x) x else 1 := by
  have hr := indicator_forall fun c : F => atom_relation (DependsOnOneCoord.coord3 (Sum.inr c)) (hWitness.reindex2 Sum.inl) (ho.reindex2 Sum.inl)
    fun u w z => u = indicator2 (w = c) * z
  refine (sum_aux_vars (hr.mul (hasSizeBound.prod_sum_size hG))).mono (by simp <;> omega)
    fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, sum_indicator_eq_mul_right]
  rw [Finset.prod_eq_single (v x) (fun c _ hc => by simp [indicator2, Ne.symm hc]) (by simp)]
  eta_reduce
  simp [indicator2]

lemma exists_conditional_table_bound (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F)
    (f : (Fin n → F) → LaurentPoly),
    (∀ y, IsSign (f y)) → (∀ i, DependsOnOneCoord (a · i)) → DependsOnOneCoord o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ hasSizeBound s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf ha ho
    exact ⟨1, by norm_num, (hasSizeBound.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => IsSign.ite_guard (hf 0) IsSign.one2).mono le_rfl fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    choose t ht hn using fun c : F => ih (ι := ι ⊕ F) (fun y => Fin.tail (a fun j => y (Sum.inl j)))
      (fun y => y (Sum.inr c)) (fun z => f (Fin.cons c z)) (fun _ => hf _)
      (fun i => (ha i.succ).reindex2 _) (DependsOnOneCoord.coord3 _)
    have hs := sum_le_sum fun c (_ : c ∈ univ) => ht c
    simp [sum_add_distrib] at hs
    exact ⟨_, by rw [pow_succ]; omega, (conditional_size_bound_by_cases (G := fun c x => f (Fin.cons c (Fin.tail (a x))))
      (ha 0) ho hn).mono le_rfl fun x => by rw [Fin.cons_self_tail]⟩

private lemma sum_unit_indicator_eq_eval (G : (Unit → F) → LaurentPoly) (c : F) :
    ∑ b : Unit → F, indicator2 (b () = c) * G b = G fun _ => c := by
  rw [Fintype.sum_eq_single fun _ => c]
  · simp [indicator2]
  · intro b hb
    rw [bool_indicator_of_false, zero_mul]
    exact fun e => hb (funext fun _ => e)

theorem representable_sign_table (ι : Type) [Fintype ι] (Φ : (ι → F) → LaurentPoly) (hΦ : ∀ x, IsSign (Φ x) := by solve_witt_identities) :
    hasSizeBound (8 * 2 ^ card ι) Φ := by
  let e := Fintype.equivFin ι
  obtain ⟨s, hs, h⟩ := exists_conditional_table_bound (card ι) (ι := ι ⊕ Unit) (fun y i => y (Sum.inl (e.symm i)))
    (fun y => y (Sum.inr ())) (fun z => Φ fun j => z (e j)) (fun _ => hΦ _) (fun _ => DependsOnOneCoord.coord3 _)
    (DependsOnOneCoord.coord3 _)
  refine (sum_aux_vars ((atom_relation (DependsOnOneCoord.coord3 (Sum.inr ())) (DependsOnOneCoord.coord3 (Sum.inr ())) (DependsOnOneCoord.coord3 (Sum.inr ()))
    fun u _ _ => u = 1).mul h)).mono (by simp <;> omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, sum_unit_indicator_eq_eval]
  simp

private lemma representable_relation (arg : RelationInput → ι) (rel : LocalRelation) : hasSizeBound 1 fun x => rel.ev fun t => x (arg t) :=
  ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => Sum.inl (arg t), fun _ => rel, by simp,
    by simp, fun x => by simp⟩

lemma representable_conditional_relation {b : (ι → F) → F} (hb : DependsOnOneCoord b) (arg : RelationInput → ι) (rel : LocalRelation) :
    hasSizeBound 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with r | ⟨tb, g, l⟩
  · refine (conditional_size_bound_by_cases (G := fun c x => (r ![c, x (arg (Sum.inl 1)), x (arg (Sum.inl 2))] : LaurentPoly))
      (DependsOnOneCoord.coord3 (arg (Sum.inl 0))) hb fun c => hasSizeBound.val (DependsOnOneCoord.coord3 (Sum.inr c))
      (DependsOnOneCoord.coord3 (Sum.inl (arg (Sum.inl 1)))) (DependsOnOneCoord.coord3 (Sum.inl (arg (Sum.inl 2)))) fun u v w =>
        if u = 1 then (r ![c, v, w] : LaurentPoly) else 1).mono (by simp) fun x => ?_
    simp only [LocalRelation.ev, Sum.elim_inl]
    congr
    ext t
    fin_cases t <;> rfl
  have h := representable_relation (ι := ι ⊕ Unit)
    (Sum.elim (fun t => if t = 0 then Sum.inr () else Sum.inl (arg (Sum.inl t)))
    fun k => Sum.inl (arg (Sum.inr k))) (Sum.inr (tb, id, l) : LocalRelation)
  refine (sum_aux_vars ((atom_relation (DependsOnOneCoord.coord3 (Sum.inr ())) (hb.reindex2 Sum.inl)
    (DependsOnOneCoord.coord3 (Sum.inl (arg (Sum.inl 0))))
    fun u w z => u = indicator2 (w = 1) * g z).mul h)).mono (by simp) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, sum_unit_indicator_eq_eval]
  eta_reduce
  by_cases hx : b x = 1 <;> simp [LocalRelation.ev, hx, indicator2]

theorem conditional_representation : HasConditionalRepresentation := by
  rintro ι s Φ b hb ⟨A, natSmulCancels, _, _, arg, rel, hA, hC, hΦ⟩
  refine (sum_aux_vars ((prod_uniform fun c => representable_conditional_relation (hb.reindex2 Sum.inl) (arg c) (rel c)).mul
    (indicator_forall fun a => atom_relation (hb.reindex2 Sum.inl) (DependsOnOneCoord.coord3 (Sum.inr a)) (DependsOnOneCoord.coord3 (Sum.inr a))
      fun u w _ => u ≠ 1 → w = 0))).mono (by omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  eta_reduce
  by_cases hx : b x = 1
  · simp [hx, hΦ]
  · simp [hx, indicator2, ← funext_iff]

lemma sum_assignments_sum_type {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → LaurentPoly) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  exact (((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ =>
    (Equiv.sumArrowEquivProdArrow A B F).symm)).sum_comp f).symm.trans
    (Fintype.sum_prod_type' fun (a : X → A → F) (b : X → B → F) => f fun g => Sum.elim (a g) (b g))

variable {Θ thetaPrime2 : (BinaryVector T → ι → F) → LaurentPoly}
lemma translated_mono_congr (h : hasTranslationInvariantSize s Θ) (hs : s ≤ s') (e : ∀ x, thetaPrime2 x = Θ x) : hasTranslationInvariantSize s' thetaPrime2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, h1.trans hs, h2.trans hs, fun x => (e x).trans (h3 x)⟩
lemma translated_product_of_local {Ψ : (BinaryVector T × ι → F) → LaurentPoly} (h : hasSizeBound s Ψ) :
    hasTranslationInvariantSize s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t =>
    (arg c t).elim (fun p => (p.1, Sum.inl p.2)) fun a => (0, Sum.inr a),
    rel, h1, h2, fun x => ?_⟩
  simp only [h3, ← sum_prod_pi]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with p | a <;> simp [hp]
lemma translated_sum_aux {B : Type} [Fintype B] {Θ : (BinaryVector T → ι ⊕ B → F) → LaurentPoly} (h : hasTranslationInvariantSize s Θ) :
    hasTranslationInvariantSize (card B + s) fun x => ∑ b : BinaryVector T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1,
    ((arg c t).2.elim (Sum.elim Sum.inl fun b => Sum.inr (Sum.inl b)) fun a => Sum.inr (Sum.inr a) :
      ι ⊕ (B ⊕ A))), rel,
    by simp <;> omega, by omega, fun x => ?_⟩
  rw [sum_assignments_sum_type]
  simp only [h3]
  refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => prod_congr rfl fun g _ =>
    prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, (i | i) | i⟩ <;> simp [hp]
lemma translated_mul (h : hasTranslationInvariantSize s Θ) (h' : hasTranslationInvariantSize s' thetaPrime2) : hasTranslationInvariantSize (s + s') fun x => Θ x * thetaPrime2 x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', otherRel, hAOther, h2', hPhiOther⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance,
    Sum.elim (fun c t => ((arg c t).1, (arg c t).2.map id .inl))
    fun c t => ((arg' c t).1, (arg' c t).2.map id .inr), Sum.elim rel otherRel,
    by simp <;> omega, by simp <;> omega, fun x => ?_⟩
  simp only [h3, hPhiOther]
  rw [sum_assignments_sum_type, sum_mul_sum]
  simp [← prod_mul_distrib, Fintype.prod_sum_type, Sum.elim_map, Function.comp_def]
lemma translated_comp_coordwise {f : (κ → F) → ι → F} (h : hasTranslationInvariantSize s Θ) (hf : ∀ i, DependsOnOneCoord (f · i)) :
    hasTranslationInvariantSize s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose j φ hj using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map j id),
    fun c => (rel c).sub2 fun t => (arg c t).2.elim φ fun _ => id, h1, h2, fun x => ?_⟩
  simp only [h3, LocalRelation.ev_substitution]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, i | a⟩ <;> simp [hp, hj]
lemma local_of_translated (h : hasTranslationInvariantSize s Θ) : hasSizeBound (2 ^ T * s) fun x : BinaryVector T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨BinaryVector T × A, BinaryVector T × C, inferInstance, inferInstance, fun p t =>
    (arg p.2 t).2.map (p.1 + (arg p.2 t).1, ·) (p.1 + (arg p.2 t).1, ·), fun p => rel p.2,
    by simp [h1], by simp [h2],
    fun x => ?_⟩
  simp only [h3]
  rw [← (Equiv.curry (BinaryVector T) A F).sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, i | b⟩ <;> simp [hp]
lemma translated_gate_constant_coord (h : hasTranslationInvariantSize s Θ) (b : ι) (v : F) : ∃ thetaPrime2 : (BinaryVector T → ι → F) → LaurentPoly, hasTranslationInvariantSize (10 * s) thetaPrime2 ∧
    ∀ x c, (∀ g, x g b = c) → thetaPrime2 x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hf : DependsOnOneCoord fun y : BinaryVector T × (ι ⊕ A) → F => (indicator2 (y (0, Sum.inl b) = v) : F) :=
    (DependsOnOneCoord.coord3 ((0 : BinaryVector T), (Sum.inl b : ι ⊕ A))).map fun u => indicator2 (u = v)
  refine ⟨_, translated_mono_congr (translated_sum_aux (translated_product_of_local ((prod_uniform fun c => representable_conditional_relation hf (arg c) (rel c)).mul
    (indicator_forall fun a => atom_relation (DependsOnOneCoord.coord3 (0, Sum.inl b)) (DependsOnOneCoord.coord3 (0, Sum.inr a))
      (DependsOnOneCoord.coord3 (0, Sum.inr a))
      fun u w _ => u ≠ v → w = 0)))) (by omega) fun _ => rfl, fun x c hx => ?_⟩
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr, hx]
  by_cases hc : c = v
  · subst hc
    simp [indicator2, h3]
  · simp only [ne_eq, hc, SignedSumProduct.boolIndicator_false, zero_ne_one, ↓reduceIte, prod_const_one, one_mul,
      not_false_eq_true, true_implies,
      SignedSumProduct.prod_boolIndicator]
    rw [Fintype.sum_eq_single 0 fun u hu => bool_indicator_of_false fun h => hu (funext fun g => funext (h g))]
    simp
lemma eq_zero_value_of_unit_invariant {b : BinaryVector T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have key : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [sum_insert hj, add_comm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g j) with e | e <;> simp [e, h, ih]
  simpa [Finset.univ_sum_single] using key univ
lemma translated_add (h : hasTranslationInvariantSize s Θ) (h' : hasTranslationInvariantSize s' thetaPrime2) : hasTranslationInvariantSize (10 * (s + s') + T + 1) fun x => Θ x + thetaPrime2 x := by
  obtain ⟨P, hP, hPSpec⟩ := translated_gate_constant_coord (translated_comp_coordwise (κ := ι ⊕ Unit) (f := fun y i => y (Sum.inl i)) h
    fun _ => DependsOnOneCoord.coord3 _) (Sum.inr ()) 0
  obtain ⟨Q, hQ, hQSpec⟩ := translated_gate_constant_coord (translated_comp_coordwise (κ := ι ⊕ Unit) (f := fun y i => y (Sum.inl i)) h'
    fun _ => DependsOnOneCoord.coord3 _) (Sum.inr ()) 1
  refine translated_mono_congr (translated_sum_aux (translated_mul (translated_mul hP hQ) (translated_product_of_local (indicator_forall fun i : Fin T =>
    atom_relation (DependsOnOneCoord.coord3 (0, Sum.inr ())) (DependsOnOneCoord.coord3 (Pi.single i 1, Sum.inr ())) (DependsOnOneCoord.coord3 (0, Sum.inr ()))
      fun u w _ => u = w)))) (by simp <;> omega) fun x => ?_
  have hElimFirst := fun c => hPSpec (fun g => Sum.elim (x g) fun _ => c) c fun _ => rfl
  have hElimSecond := fun c => hQSpec (fun g => Sum.elim (x g) fun _ => c) c fun _ => rfl
  rw [← Fintype.sum_of_injective (fun (c : F) (_ : BinaryVector T) (_ : Unit) => c)
    (fun c c' e => congrFun (congrFun e 0) ()) _ _ ?_ fun _ => rfl]
  · rw [show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
    simp [hElimFirst, hElimSecond]
  · intro u hu
    simp only [Sum.elim_inr, add_zero, SignedSumProduct.prod_boolIndicator]
    rw [bool_indicator_of_false, mul_zero]
    intro hAll
    exact hu ⟨u 0 (), funext fun g => funext fun _ =>
      (eq_zero_value_of_unit_invariant (b := fun g => u g ()) (fun g i => (hAll g i).symm) g).symm⟩

theorem translated_representation_laws : TranslatedRepresentationLaws :=
  ⟨fun h hs => translated_mono_congr h hs fun _ => rfl,
    fun h => translated_mono_congr (translated_product_of_local (reindex_vars h fun i => ((0 : BinaryVector _), i))) le_rfl fun x => by simp,
    translated_mul, translated_add, translated_sum_aux, translated_comp_coordwise, local_of_translated⟩
lemma hasTranslationInvariantSize.lift' {V V' : Val} (h : V.Le V') {Θ : (BinaryVector T → ι → F) → LaurentPoly} (H : @hasTranslationInvariantSize V _ _ s Θ) :
    @hasTranslationInvariantSize V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hr using fun c => LocalRelation.nonempty_lift_int h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => (h3 x).trans
    (sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
(hr c _).symm)⟩
lemma hasTranslationInvariantSize.lift (H : @hasTranslationInvariantSize Val.empty2 _ _ s Θ) : hasTranslationInvariantSize s Θ := hasTranslationInvariantSize.lift' (Val.empty_le _) H
end
end AuxiliaryTheory.SignedSumProduct
