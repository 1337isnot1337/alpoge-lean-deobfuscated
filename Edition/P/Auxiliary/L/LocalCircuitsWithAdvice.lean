/- Reading edition
Under the valuation bounds, the weighted norm is ≤ 2 per local relation and ≤ 2^(2s) for a
size-s circuit. Bounds variable support and gives weight, sum and threshold constructions.
For families with advice, proves closure, then localization and substitution for T ≥ 10^8.
-/

module

public import P.Auxiliary.S.SmallCircuitsForArithmeticChecks
public import P.Auxiliary.W.WeightedLaurentNormsAndTruncation
import P.Auxiliary.H.HypercubeWeightThresholds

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
variable [V : Val]
variable {ι κ I : Type} {s s' α α' T D lo hi x : ℕ}

lemma LocalRelation.norm_le_two (f : LocalRelation) (hV : V.withinBounds D lo hi) (v) : weightedCoeffNorm D (f.ev v) ≤ 2 := by
  rcases f with f | c
  · exact (IsSign.coe _).norm_le_one.trans one_le_two
  · simp only [LocalRelation.ev, Sum.elim_inr]
    split_ifs
    exacts [norm_mono_le_two ((hV _).2.2 _), by simp]
lemma LocalRelation.varsInRange (f : LocalRelation) (hV : V.withinBounds D lo hi) (v) : VarsInRange lo hi (f.ev v) := by
  rcases f with f | c
  · exact (IsSign.coe _).varsInRange
  · simp only [LocalRelation.ev, Sum.elim_inr]
    split_ifs
    exacts [supportedIn_mono _ (hV _).1 (hV _).2.1, IsSign.one2.varsInRange]

lemma hasSizeBound.norm_le_two_pow {Φ : (ι → F) → LaurentPoly} (h : hasSizeBound s Φ) (hV : V.withinBounds D lo hi) (x) : weightedCoeffNorm D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have term : ∀ a : A → F, weightedCoeffNorm D (∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)) ≤ 2 ^ s := fun a =>
    calc _ ≤ _ := norm_prod_le ..
      _ ≤ ∏ _c : C, (2 : ℝ) := prod_le_prod₀ (fun _ _ => normOf_nonneg ..) fun c _ => (rel c).norm_le_two hV _
      _ ≤ 2 ^ s := by rw [prod_const, card_univ]; exact pow_le_pow_right₀ one_le_two h2
  rw [h3]
  calc _ ≤ _ := norm_sum_le2 ..
    _ ≤ ∑ _a : A → F, (2 : ℝ) ^ s := sum_le_sum fun a _ => term a
    _ = 2 ^ card A * 2 ^ s := by simp
    _ ≤ 2 ^ s * 2 ^ s := by gcongr; exact one_le_two
    _ = _ := by rw [← pow_add, two_mul]
lemma hasSizeBound.varsInRange {Φ : (ι → F) → LaurentPoly} (h : hasSizeBound s Φ) (hV : V.withinBounds D lo hi) (x) : VarsInRange lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, h3⟩ := h
  rw [h3]
  exact VarsInRange.sum2 fun a _ => VarsInRange.finset_prod fun c _ => (rel c).varsInRange hV _
omit V in
lemma Val.empty_withinBounds : Val.empty2.withinBounds D lo hi := fun t => t.elim

lemma weight_count_circuit [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F}
    (ha : ∀ j, DependsOnOneCoord (a · j)) (ho : ∀ i, DependsOnOneCoord (o · i)) :
    hasSizeBound (1000 * (card J + w + 1)) fun x => indicator2 (binaryEncode (o x) = wt (a x)) :=
  of_size_le (Size2.auxiliary_binary_weight_eq ha ho) (by omega)
lemma sum_binary_circuit [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, DependsOnOneCoord (a · j i)) (ho : ∀ i, DependsOnOneCoord (o · i)) :
    hasSizeBound (1000 * (card J * (v + 1) + w + 1)) fun x => indicator2 (binaryEncode (o x) = ∑ j, binaryEncode (a x j)) :=
  of_size_le (Size2.auxiliary_binary_sum ha ho) (by omega)
lemma weight_sum_le_local {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, DependsOnOneCoord (a · j)) (σ : ℕ)
    (hIndexJ : card J ≤ 2 ^ T) : hasTranslationInvariantSize (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : BinaryVector T → ι → F =>
      indicator2 (∑ g, wt (a (x g)) ≤ σ) := local_rules.mono (Size2.weight_test_cost_bound ha σ hIndexJ) (by omega)
lemma unary_threshold_circuit [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, DependsOnOneCoord (a · i))
    (ho : ∀ i, DependsOnOneCoord (o · i)) : hasSizeBound (1000 * (n + w + 1)) fun x => indicator2 (∀ j, o x j = indicator2 (j.1 < binaryEncode (a x))) :=
  of_size_le (Size2.auxiliary_binary_prefix ha ho) (by omega)

namespace hasFamilySizeWithAdvice
variable {Φ Ψ : I → (BinaryVector T → ι → F) → LaurentPoly}
lemma of_translationInvariant {Θ : (BinaryVector T → ι → F) → LaurentPoly} (h : hasTranslationInvariantSize s Θ) : hasFamilySizeWithAdvice s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, 0, by simp, local_rules.comp (f := fun x i => x (.inr i)) h fun _ => .coord3 _, fun _ _ => rfl⟩
lemma prod_of_hasSizeBound {f : (ι → F) → LaurentPoly} (h : hasSizeBound s f) : hasFamilySizeWithAdvice s 0 fun (_ : I) (x : BinaryVector T → ι → F) => ∏ g, f (x g) := of_translationInvariant (local_rules.loc h)
lemma mono (h : hasFamilySizeWithAdvice s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : hasFamilySizeWithAdvice s' α' Ψ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := h
  ⟨D, i, Θ, d, p.trans b, local_rules.mono q a, fun i x => (r i x).trans (e i x)⟩
lemma reindexFamily {I' : Type} (h : hasFamilySizeWithAdvice s α Φ) (r : I' → I) : hasFamilySizeWithAdvice s α fun i => Φ (r i) :=
  let ⟨D, i, Θ, d, p, q, e⟩ := h
  ⟨D, i, Θ, fun i => d (r i), p, q, fun i => e (r i)⟩
lemma comp (h : hasFamilySizeWithAdvice s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, DependsOnOneCoord (f · i)) :
    hasFamilySizeWithAdvice s α fun i x => Φ i fun g => f (x g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, local_rules.comp (f := fun x => Sum.elim (fun i => x (.inl i)) (f fun i => x (.inr i))) q
    (by rintro (i | i); exacts [.coord3 _, (hf i).reindex2 _]), fun _ _ => by exact r _ _⟩
lemma reindex2 (h : hasFamilySizeWithAdvice s α Φ) (r : ι → κ) : hasFamilySizeWithAdvice s α fun i x => Φ i fun g j => x g (r j) := h.comp _ fun _ => .coord3 _
lemma mul (h : hasFamilySizeWithAdvice s α Φ) (h' : hasFamilySizeWithAdvice s' α' Ψ) : hasFamilySizeWithAdvice (s + s') (α + α') fun i x => Φ i x * Ψ i x :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  let ⟨D', _, _, d', p', q', r'⟩ := h'
  ⟨D ⊕ D', inferInstance, _, fun i g => Sum.elim (d i g) (d' i g), by simp; omega, local_rules.mul
    (local_rules.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) fun i => x (.inr i)) q
      (by rintro (_ | _) <;> exact .coord3 _))
    (local_rules.comp (f := fun x => Sum.elim (fun i => x (.inl (.inr i))) fun i => x (.inr i)) q'
      (by rintro (_ | _) <;> exact .coord3 _)),
    fun i x => by exact congrArg₂ (· * ·) (r i x) (r' i x)⟩
lemma prod_families {J : Type} [Fintype J] {Φ : J → I → (BinaryVector T → ι → F) → LaurentPoly} (h : ∀ j, hasFamilySizeWithAdvice s α (Φ j)) :
    hasFamilySizeWithAdvice (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key : ∀ S : Finset J, hasFamilySizeWithAdvice (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact (prod_of_hasSizeBound (s := 0) representable_one).mono (by simp) (by simp) fun _ _ => by simp
    | insert j S hj ih =>
      exact ((h j).mul ih).mono (by rw [card_insert_of_notMem hj]; linarith)
        (by rw [card_insert_of_notMem hj]; linarith) fun _ _ => by rw [prod_insert hj]
  exact key univ
lemma sum2 [Fintype κ] {Φ : I → (BinaryVector T → ι ⊕ κ → F) → LaurentPoly} (h : hasFamilySizeWithAdvice s α Φ) :
    hasFamilySizeWithAdvice (card κ + s) α fun i x => ∑ b : BinaryVector T → κ → F, Φ i fun g => Sum.elim (x g) (b g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, local_rules.sum (local_rules.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) (Sum.elim
    (fun i => x (.inl (.inr i))) fun i => x (.inr i))) q (by rintro (_ | _ | _) <;> exact .coord3 _)),
    fun _ _ => sum_congr rfl fun _ _ => by exact r _ _⟩
lemma fix_advice [Fintype κ] {Φ : I → (BinaryVector T → ι ⊕ κ → F) → LaurentPoly} (h : hasFamilySizeWithAdvice s α Φ) (c : I → BinaryVector T → κ → F) :
    hasFamilySizeWithAdvice s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  ⟨D ⊕ κ, inferInstance, _, fun i g => Sum.elim (d i g) (c i g), by simpa,
    local_rules.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i)))
      (Sum.elim (fun i => x (.inr i)) fun i => x (.inl (.inr i)))) q (by rintro (_ | _ | _) <;> exact .coord3 _),
    fun _ _ => by exact r _ _⟩
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @hasFamilySizeWithAdvice V _ _ _ s α Φ) : @hasFamilySizeWithAdvice V' _ _ _ s α Φ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := H
  ⟨D, i, Θ, d, p, @hasTranslationInvariantSize.lift' V _ _ _ V V' h Θ q, r⟩
lemma localize [Fintype κ] (ten_pow_eight_le_T : 10 ^ 8 ≤ T) {f : I → (BinaryVector T × κ → F) → LaurentPoly} (h : ∀ i, hasPlainSizeBound (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    hasFamilySizeWithAdvice (x * T ^ 4) (x * T ^ 2) fun i (y : BinaryVector T → κ → F) => f i fun p => y p.1 p.2 := by
  obtain ⟨D, i, Θ, a, b, c⟩ := localization_rule κ T x (T + 2)
    (by have := @Nat.lt_two_pow_self T; rw [pow_add]; omega) (by omega)
  choose d hd using fun i => c (f i) (h i)
  refine ⟨D, i, Θ, d, a.trans ?_, local_rules.mono b ?_, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T), Nat.mul_le_mul_left (x * T) ten_pow_eight_le_T]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T ^ 3), Nat.mul_le_mul_left (x * T ^ 3) ten_pow_eight_le_T]
lemma subst_computed_inputs [Fintype κ] (ten_pow_eight_le_T : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ] {Φ : I → (BinaryVector T → ι ⊕ κ → F) → LaurentPoly} (H : hasFamilySizeWithAdvice s α Φ)
    (r : μ → ι) (G : I → (BinaryVector T × μ → F) → BinaryVector T × κ → F) (h : ∀ i, hasGraphSizeBound (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : hasFamilySizeWithAdvice (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) :=
  (((localize ten_pow_eight_le_T (fun i => @reindex_vars Val.empty2 _ _ _ _ (h i) (Equiv.prodSumDistrib _ μ κ).symm) (by simpa) h2).reindex2
    (Sum.map r id)).mul H).sum2.mono (by omega) le_rfl fun i y =>
    (sum_congr rfl fun b _ => congrArg (· * _) (bool_indicator_congr (by simp [funext_iff]))).trans
      (sum_indicator_eq_mul_right (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) _)
end hasFamilySizeWithAdvice

end
end AuxiliaryTheory.SignedSumProduct
