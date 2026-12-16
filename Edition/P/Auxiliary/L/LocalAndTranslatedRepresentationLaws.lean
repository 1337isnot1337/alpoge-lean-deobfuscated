/- Reading edition
Bounds sign tables on n bits by 8 · 2ⁿ and the map returning Φ or 1 according to
a single-coordinate test by 10 times the size bound for Φ. Proves closure and
valuation lifting for translation-invariant size.
-/

module

public import P.Auxiliary.A.AuxiliarySpaceCircuitCalculus
import P.Auxiliary.V.ValuationRelationSubstitution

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
def HasTranslatedTagConsistencyBound : Prop := ∀ (ι J CodeBit Kv : Type) [Fintype J] [Fintype CodeBit] [Fintype Kv] (σ T : ℕ) (ad : Fin T → ι)
  (tag : (ι → F) → J → CodeBit → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, DependsOnOneCoord (tag · j k)) → (∀ j k, DependsOnOneCoord (val · j k)) → ∃ Θ : (BinaryVector T → ι → F) → LaurentPoly,
  hasTranslationInvariantSize (1000 * card J * (card CodeBit + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = indicator2 (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def HasActiveSelectionBound : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, DependsOnOneCoord (act · j)) → (∀ j k, DependsOnOneCoord (val · j k)) → (∀ j k, DependsOnOneCoord (out · j k)) →
  hasSizeBound (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    indicator2 (∀ i : Fin n, out x i = valueAtRank (act x · = 1) (val x) i)
def HasUniversalTranslatedEvaluator : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (BinaryVector T → D ⊕ P → F) → LaurentPoly),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧ hasTranslationInvariantSize (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (BinaryVector T × P → F) → LaurentPoly, hasPlainSizeBound (s * 2 ^ T) Φ → ∃ d : BinaryVector T → D → F,
      ∀ x : BinaryVector T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure TranslatedRepresentationLaws : Prop where
  mono : ∀ {T ι s s'} {Θ : (BinaryVector T → ι → F) → LaurentPoly}, hasTranslationInvariantSize s Θ → s ≤ s' → hasTranslationInvariantSize s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → LaurentPoly}, hasSizeBound s Φ → hasTranslationInvariantSize s fun x : BinaryVector T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ thetaPrime2 : (BinaryVector T → ι → F) → LaurentPoly}, hasTranslationInvariantSize s Θ → hasTranslationInvariantSize s' thetaPrime2 → hasTranslationInvariantSize (s + s') fun x => Θ x * thetaPrime2 x
  add : ∀ {T ι s s'} {Θ thetaPrime2 : (BinaryVector T → ι → F) → LaurentPoly}, hasTranslationInvariantSize s Θ → hasTranslationInvariantSize s' thetaPrime2 →
    hasTranslationInvariantSize (10 * (s + s') + T + 1) fun x => Θ x + thetaPrime2 x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (BinaryVector T → ι ⊕ B → F) → LaurentPoly}, hasTranslationInvariantSize s Θ →
    hasTranslationInvariantSize (card B + s) fun x => ∑ b : BinaryVector T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (BinaryVector T → ι → F) → LaurentPoly} {f : (κ → F) → ι → F}, hasTranslationInvariantSize s Θ → (∀ i, DependsOnOneCoord (f · i)) →
    hasTranslationInvariantSize s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (BinaryVector T → ι → F) → LaurentPoly}, hasTranslationInvariantSize s Θ →
    hasSizeBound (2 ^ T * s) fun x : BinaryVector T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma representable_one : hasSizeBound s fun _ : ι → F => 1 :=
  (hasSizeBound.prod_sum_size (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 0) nofun).mono (by simp) fun _ => by simp

lemma exists_conditional_table_bound (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F) (f : (Fin n → F) → LaurentPoly),
    (∀ y, IsSign (f y)) → (∀ i, DependsOnOneCoord (a · i)) → DependsOnOneCoord o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ hasSizeBound s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf _ ho
    exact ⟨1, by simp, hasSizeBound_of_pointwise_eq (hasSizeBound.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => (hf 0).ite_guard .one2) fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    have v : ∀ t, DependsOnOneCoord fun x : ι ⊕ F → F => x (.inr t) := fun t => DependsOnOneCoord.coord3 _
    have k := fun c : F => ih (fun x i => a (fun j => x (.inl j)) i.succ) _
      (fun y => f (Fin.cons c y)) (fun _ => hf _) (fun i => (ha _).reindex2 Sum.inl) (v c)
    obtain ⟨s0, h0, hPropZero⟩ := k 0
    obtain ⟨s1, h1, k1_2⟩ := k 1
    refine ⟨_, ?_, hasSizeBound_of_pointwise_eq (sum_aux_vars ((indicator_forall fun c => atom_relation ((ha 0).reindex2 Sum.inl) (ho.reindex2 Sum.inl) (v c)
      fun p q r => r = if p = c then q else 0).mul (hPropZero.mul k1_2))) fun x => ?_⟩
    · simp; omega
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff]
      rw [show f (a x) = f (Fin.cons (a x 0) fun i => a x i.succ) from congrArg f (Fin.cons_self_tail _).symm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (a x 0) with c | c <;> simp [c]
theorem representable_sign_table (ι : Type) [Fintype ι] (Φ : (ι → F) → LaurentPoly) (hΦ : ∀ x, IsSign (Φ x) := by solve_isSign) :
    hasSizeBound (8 * 2 ^ card ι) Φ := by
  obtain ⟨s, h, k⟩ := exists_conditional_table_bound (card ι) (ι := ι ⊕ Unit) (fun x i => x (.inl ((Fintype.equivFin ι).symm i)))
    (fun x => x (.inr ())) (fun y => Φ fun i => y (Fintype.equivFin ι i)) (fun _ => hΦ _) (fun _ => DependsOnOneCoord.coord3 _)
    (DependsOnOneCoord.coord3 _)
  refine hasSizeBound_of_pointwise_eq (of_size_le (sum_aux_vars ((atom_relation (DependsOnOneCoord.coord3 (.inr ())) (DependsOnOneCoord.coord3 (.inr ())) (DependsOnOneCoord.coord3 (.inr ()))
    fun u _ _ => u = 1).mul k)) (by simp; omega)) fun x => ?_
  simpa [funext_iff, Unique.forall_iff] using (sum_indicator_eq_mul_right (1 : Unit → F) fun b => if b () = 1 then Φ x else 1).symm
private lemma representable_relation (arg : RelationInput → ι) (rel : LocalRelation) : hasSizeBound 1 fun x => rel.ev fun t => x (arg t) :=
  auxiliarySpace_iff.2 ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => .inl (arg t), fun _ => rel, by simp, by simp,
    fun x => by simp⟩
private lemma representable_conditional_sign {b : (ι → F) → F} (hb : DependsOnOneCoord b) (arg : Fin 3 → ι) (rel : (Fin 3 → F) → SignType) :
    hasSizeBound 8 fun x => if b x = 1 then (rel fun t => x (arg t) : SignType) else 1 := by
  have v : ∀ t, DependsOnOneCoord fun x : ι ⊕ F → F => x (.inr t) := fun t => DependsOnOneCoord.coord3 _
  have w : ∀ t, DependsOnOneCoord fun x : ι ⊕ F → F => x (.inl (arg t)) := fun t => DependsOnOneCoord.coord3 _
  have k := fun c => hasSizeBound.val (v c) (w 1) (w 2) fun y p q => if y = 1 then (rel ![c, p, q] : SignType) else 1
  refine hasSizeBound_of_pointwise_eq (of_size_le (sum_aux_vars ((indicator_forall fun c => atom_relation (w 0) (hb.reindex2 Sum.inl) (v c)
    fun p q r => r = if p = c then q else 0).mul ((k 0).mul (k 1)))) (by simp)) fun x => ?_
  have e : (fun t => x (arg t)) = ![x (arg 0), x (arg 1), x (arg 2)] := by
    ext t; fin_cases t <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, e]
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (x (arg 0)) with c | c <;> simp [c]
lemma representable_conditional_relation {b : (ι → F) → F} (hb : DependsOnOneCoord b) (arg : RelationInput → ι) (rel : LocalRelation) :
    hasSizeBound 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with rel | ⟨t, gate, lit⟩
  · exact representable_conditional_sign hb (fun t => arg (.inl t)) rel
  have v : DependsOnOneCoord fun x : ι ⊕ Unit → F => x (.inr ()) := DependsOnOneCoord.coord3 _
  refine hasSizeBound_of_pointwise_eq (of_size_le (sum_aux_vars ((atom_relation (hb.reindex2 Sum.inl) (DependsOnOneCoord.coord3 (.inl (arg (.inl 0)))) v
    fun p q r => r = if p = 1 then gate q else 0).mul
    (representable_relation (Sum.elim (fun _ => .inr ()) fun k => .inl (arg (.inr k))) (.inr (t, id, lit))))) (by simp)) fun x => ?_
  have e : ∀ (c : F) (G : F → LaurentPoly), ∑ u : Unit → F, indicator2 (u () = c) * G (u ()) = G c := fun c G => by
    simpa [funext_iff, Unique.forall_iff] using sum_indicator_eq_mul_right (fun _ : Unit => c) fun u => G (u ())
  refine Eq.trans ?_ (e (if b x = 1 then gate (x (arg (.inl 0))) else 0) fun u =>
    if u = 1 then mono (Val.var t) (Val.φ t fun k => lit k (x (arg (.inr k)))) else 1).symm
  by_cases h : b x = 1 <;> simp [h, LocalRelation.ev]
theorem conditional_representation : HasConditionalRepresentation := fun ι s Φ b hb h => by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := auxiliarySpace_iff.1 h
  refine hasSizeBound_of_pointwise_eq (of_size_le (sum_aux_vars ((prod_uniform fun c => representable_conditional_relation (hb.reindex2 Sum.inl) (arg c) (rel c)).mul
    (indicator_forall fun a : A => atom_relation (hb.reindex2 Sum.inl) (DependsOnOneCoord.coord3 (.inr a)) (DependsOnOneCoord.coord3 (.inr a))
      fun c p _ => c ≠ 1 → p = 0))) (by omega)) fun x => ?_
  by_cases hx : b x = 1
  · simp [hx, h3]
  · simpa [hx, funext_iff] using (sum_indicator_eq_mul_right (K := LaurentPoly) (0 : A → F) fun _ => 1).symm

lemma sum_assignments_sum_type {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → LaurentPoly) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
    fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
    fun a => by congr 1; ext x (l | l) <;> rfl

variable {Θ thetaPrime2 : (BinaryVector T → ι → F) → LaurentPoly}
lemma translated_mono_congr (h : hasTranslationInvariantSize s Θ) (hs : s ≤ s') (e : ∀ x, thetaPrime2 x = Θ x) : hasTranslationInvariantSize s' thetaPrime2 := by
  obtain ⟨A, C, a, c, d, f, g, i, j⟩ := h
  exact ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => (e x).trans (j x)⟩
lemma translated_product_of_local {Ψ : (BinaryVector T × ι → F) → LaurentPoly} (h : hasSizeBound s Ψ) :
    hasTranslationInvariantSize s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := auxiliarySpace_iff.1 h
  refine ⟨A, C, _, _, fun c t => (arg c t).elim (fun p => (p.1, .inl p.2)) fun a => (0, .inr a), rel,
    h1, h2, fun x => ?_⟩
  simp only [h3, ← sum_prod_pi]
  congr! with u _ g _ c _ t
  cases arg c t <;> simp
lemma translated_sum_aux {B : Type} [Fintype B] {Θ : (BinaryVector T → ι ⊕ B → F) → LaurentPoly} (h : hasTranslationInvariantSize s Θ) :
    hasTranslationInvariantSize (card B + s) fun x => ∑ b : BinaryVector T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1, Equiv.sumAssoc _ _ _ (arg c t).2), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, sum_assignments_sum_type]
  congr! with b _ u _ g _ c _ t
  rcases (arg c t).2 with (_ | _) | _ <;> rfl
lemma translated_mul (h : hasTranslationInvariantSize s Θ) (h' : hasTranslationInvariantSize s' thetaPrime2) : hasTranslationInvariantSize (s + s') fun x => Θ x * thetaPrime2 x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', relRight, hCardALe, hCardCLe, hFinal⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance, Sum.elim
    (fun c t => ((arg c t).1, (arg c t).2.map id .inl)) fun c t => ((arg' c t).1, (arg' c t).2.map id .inr),
    Sum.elim rel relRight, by simp; omega, by simp; omega, fun x => ?_⟩
  simp only [h3, hFinal, sum_assignments_sum_type, sum_mul_sum, Fintype.prod_sum_type, prod_mul_distrib, Sum.elim_inl,
    Sum.elim_inr]
  congr! with b _ u _ g _ c _ t g _ c _ t
  · cases (arg c t).2 <;> rfl
  · cases (arg' c t).2 <;> rfl
lemma translated_comp_coordwise {f : (κ → F) → ι → F} (h : hasTranslationInvariantSize s Θ) (hf : ∀ i, DependsOnOneCoord (f · i)) :
    hasTranslationInvariantSize s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map r id),
    fun c => (rel c).sub2 fun t => Sum.elim φ (fun _ => id) (arg c t).2, h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [LocalRelation.ev_substitution]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  cases (arg c t).2
  exacts [e _ _, rfl]
lemma local_of_translated (h : hasTranslationInvariantSize s Θ) : hasSizeBound (2 ^ T * s) fun x : BinaryVector T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine auxiliarySpace_iff.2 ⟨BinaryVector T × A, BinaryVector T × C, inferInstance, inferInstance, fun c t =>
    (arg c.2 t).2.map (c.1 + (arg c.2 t).1, ·) (c.1 + (arg c.2 t).1, ·), fun c => rel c.2,
    by simpa using h1, by simpa using h2, fun x => ?_⟩
  rw [h3, ← (Equiv.curry _ _ F).sum_comp]
  simp only [Fintype.prod_prod_type]
  congr! with u _ g _ c _ t
  cases (arg c t).2 <;> rfl
lemma translated_gate_constant_coord (h : hasTranslationInvariantSize s Θ) (b : ι) (v : F) : ∃ thetaPrime2 : (BinaryVector T → ι → F) → LaurentPoly, hasTranslationInvariantSize (10 * s) thetaPrime2 ∧
    ∀ x c, (∀ g, x g b = c) → thetaPrime2 x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hb : DependsOnOneCoord fun x : BinaryVector T × (ι ⊕ A) → F => indicator2 (x (0, .inl b) = v) :=
    (DependsOnOneCoord.coord3 _).map fun c => indicator2 (c = v)
  refine ⟨_, translated_mono_congr (translated_sum_aux (translated_product_of_local ((prod_uniform fun c => representable_conditional_relation hb (arg c) (rel c)).mul
    (indicator_forall fun a : A => atom_relation hb (DependsOnOneCoord.coord3 (0, .inr a)) hb fun c p _ => c ≠ 1 → p = 0))))
    (by omega) fun _ => rfl, fun x c hc => ?_⟩
  by_cases hx : c = v
  · simp [hx, h3, hc]
  · simpa [hx, hc, funext_iff, prod_boolIndicator] using (sum_indicator_eq_mul_right (K := LaurentPoly) (0 : BinaryVector T → A → F) fun _ => 1)
lemma eq_zero_value_of_unit_invariant {b : BinaryVector T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with c | c <;> simp [c, h]
  simpa [univ_sum_single] using this univ
lemma translated_add (h : hasTranslationInvariantSize s Θ) (h' : hasTranslationInvariantSize s' thetaPrime2) : hasTranslationInvariantSize (10 * (s + s') + T + 1) fun x => Θ x + thetaPrime2 x := by
  obtain ⟨A, a1, a2⟩ := translated_gate_constant_coord (translated_comp_coordwise (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h
    fun _ => DependsOnOneCoord.coord3 _) (.inr ()) 0
  obtain ⟨B, hBLeft, hBRight⟩ := translated_gate_constant_coord (translated_comp_coordwise (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h'
    fun _ => DependsOnOneCoord.coord3 _) (.inr ()) 1
  refine translated_mono_congr (translated_sum_aux (translated_mul (translated_product_of_local (indicator_forall fun i : Fin T => atom_relation (DependsOnOneCoord.coord3 (Pi.single i 1, .inr ()))
    (DependsOnOneCoord.coord3 (0, .inr ())) (DependsOnOneCoord.coord3 (0, .inr ())) fun p q _ => p = q)) (translated_mul a1 hBLeft))) (by simp; omega)
    fun x => ?_
  rw [← Fintype.sum_of_injective (fun (c : F) _ _ => c) (fun a b h => congrFun₂ h 0 ())
    (fun c => (if c = 0 then Θ x else 1) * if c = 1 then thetaPrime2 x else 1) _ (fun u hu => ?_) fun c => ?_]
  · rw [show (univ : Finset F) = {0, 1} from rfl]; simp
  · by_contra hNonzero
    rw [prod_boolIndicator] at hNonzero
    have := of_indicator_ne_zero (left_ne_zero_of_mul hNonzero)
    exact hu ⟨u 0 (), funext₂ fun g _ => (eq_zero_value_of_unit_invariant (b := (u · ())) (by simpa using this) g).symm⟩
  · rw [a2 _ c fun _ => rfl, hBRight _ c fun _ => rfl]; simp

theorem translated_representation_laws : TranslatedRepresentationLaws := ⟨fun h hs => translated_mono_congr h hs fun _ => rfl,
  fun h => translated_mono_congr (translated_product_of_local (reindex_vars h (0, ·))) le_rfl fun _ => by simp, translated_mul, translated_add, translated_sum_aux, translated_comp_coordwise, local_of_translated⟩
lemma hasTranslationInvariantSize.lift' {V V' : Val} (h : V.Le V') {Θ : (BinaryVector T → ι → F) → LaurentPoly} (H : @hasTranslationInvariantSize V _ _ s Θ) :
    @hasTranslationInvariantSize V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose relLifted r e using fun c => LocalRelation.exists_lift_of_le h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), relLifted, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ => (e c _).symm
lemma hasTranslationInvariantSize.lift (H : @hasTranslationInvariantSize Val.empty2 _ _ s Θ) : hasTranslationInvariantSize s Θ := hasTranslationInvariantSize.lift' (Val.empty_le _) H
end
end AuxiliaryTheory.SignedSumProduct
