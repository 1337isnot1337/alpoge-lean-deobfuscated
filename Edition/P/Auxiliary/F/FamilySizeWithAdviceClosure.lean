/- Reading edition
Establishes closure properties of advice-augmented translation-invariant circuit size
bounds under monotonicity, reindexing, coordinatewise composition, products, summation
over fresh variables, fixing advice and substitution, plus weight-counting, binary-sum and
unary-threshold circuits.
-/

module

public import P.Auxiliary.C.CircuitIndicatorsForBinaryEncodings
public import P.Auxiliary.L.LaurentNormAndPrefixEvaluation
import P.Auxiliary.C.CubePartialSumsAndWeightThreshold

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

lemma LocalRelation.norm_from_zero_le (f : LocalRelation) (hV : V.withinBounds D lo hi) (v) : norm2 D (f.ev v) ≤ 2 := by
  rcases f with f | c <;> simp only [LocalRelation.ev, Sum.elim_inl, Sum.elim_inr]
  · exact (IsSign.coe _).norm_from_zero_le.trans one_le_two
  · split_ifs
    exacts [norm_mono_le_two ((hV c.1).2.2 _), by norm_num]
lemma LocalRelation.varsInRange (f : LocalRelation) (hV : V.withinBounds D lo hi) (v) : VarsInRange lo hi (f.ev v) := by
  rcases f with f | c <;> simp only [LocalRelation.ev, Sum.elim_inl, Sum.elim_inr]
  · exact (IsSign.coe _).varsInRange
  · split_ifs
    exacts [supportedIn_mono _ (hV c.1).1 (hV c.1).2.1, IsSign.one2.varsInRange]

lemma hasSizeBound.norm_from_zero_le {Φ : (ι → F) → LaurentPoly} (h : hasSizeBound s Φ) (hV : V.withinBounds D lo hi) (x) :
    norm2 D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := h
  rw [e]
  calc _ ≤ ∑ _a : A → F, ∏ _c : C, (2 : ℝ) := (norm_sum_le2 _ _).trans <| sum_le_sum fun a _ =>
        (norm_prod_le _ _).trans <|
          prod_le_prod₀ (fun c _ => normOf_nonneg _ _) fun c _ => (rel c).norm_from_zero_le hV _
    _ = 2 ^ (card A + card C) := by simp [Fintype.card_fun, ZMod.card, pow_add]
    _ ≤ 2 ^ (2 * s) := pow_le_pow_right₀ one_le_two (by omega)
lemma hasSizeBound.varsInRange {Φ : (ι → F) → LaurentPoly} (h : hasSizeBound s Φ) (hV : V.withinBounds D lo hi) (x) : VarsInRange lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, e⟩ := h
  rw [e]
  exact VarsInRange.sum2 fun a _ => VarsInRange.abelianProd fun c _ => (rel c).varsInRange hV _
omit V in
lemma Val.empty_withinBounds : Val.empty2.withinBounds D lo hi :=
  fun t => t.elim

lemma weight_count_circuit [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F}
    {o : (ι → F) → Fin w → F}
    (ha : ∀ j, DependsOnOneCoord (a · j)) (ho : ∀ i, DependsOnOneCoord (o · i)) :
    hasSizeBound (1000 * (card J + w + 1)) fun x => indicator2 (binaryEncode (o x) = wt (a x)) :=
  of_size_le (Size2.count2 ha ho) (by omega)
lemma sum_binary_circuit [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, DependsOnOneCoord (a · j i)) (ho : ∀ i, DependsOnOneCoord (o · i)) :
    hasSizeBound (1000 * (card J * (v + 1) + w + 1)) fun x => indicator2 (binaryEncode (o x) = ∑ j, binaryEncode (a x j)) :=
  of_size_le (Size2.auxiliary_binary_sum ha ho) (by generalize card J * (v + 1) = m; omega)
lemma weight_sum_le_local {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, DependsOnOneCoord (a · j)) (σ : ℕ)
    (hIndexJ : card J ≤ 2 ^ T) : hasTranslationInvariantSize (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : BinaryVector T → ι → F =>
      indicator2 (∑ g, wt (a (x g)) ≤ σ) :=
  translated_mono_congr (Size2.weight_test_cost_bound ha σ hIndexJ) (by generalize card J + (T + 1) ^ 2 = m; omega) fun _ => rfl
lemma unary_threshold_circuit [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F}
    (ha : ∀ i, DependsOnOneCoord (a · i)) (ho : ∀ i, DependsOnOneCoord (o · i)) :
    hasSizeBound (1000 * (n + w + 1)) fun x => indicator2 (∀ j, o x j = indicator2 (j.1 < binaryEncode (a x))) :=
  of_size_le (Size2.auxiliary_binary_prefix ha ho) (by omega)

namespace hasFamilySizeWithAdvice
variable {Φ Ψ : I → (BinaryVector T → ι → F) → LaurentPoly}
lemma of_dist_le2 {Θ : (BinaryVector T → ι → F) → LaurentPoly} (h : hasTranslationInvariantSize s Θ) : hasFamilySizeWithAdvice s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, fun _ _ => Empty.elim, by simp,
    translated_comp_coordwise (f := (· ∘ Sum.inr)) h fun i => DependsOnOneCoord.coord3 (Sum.inr i), fun _ _ => rfl⟩
lemma compare_of_coordinate_dependence {f : (ι → F) → LaurentPoly} (h : hasSizeBound s f) :
    hasFamilySizeWithAdvice s 0 fun (_ : I) (x : BinaryVector T → ι → F) => ∏ g, f (x g) :=
  of_dist_le2 (translated_mono_congr (translated_product_of_local (reindex_vars h fun i => ((0 : BinaryVector T), i))) le_rfl fun x => by simp)
lemma mono (h : hasFamilySizeWithAdvice s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : hasFamilySizeWithAdvice s' α' Ψ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  exact ⟨D, _, Θ, d, hD.trans b, translated_mono_congr hΘ a fun _ => rfl, fun i x => Eq.trans (r i x) (e i x)⟩
lemma weightedColumnBlocks {I' : Type} (h : hasFamilySizeWithAdvice s α Φ) (r : I' → I) : hasFamilySizeWithAdvice s α fun i => Φ (r i) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := h
  exact ⟨D, _, Θ, fun i => d (r i), hD, hΘ, fun i => e (r i)⟩
lemma comp (h : hasFamilySizeWithAdvice s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, DependsOnOneCoord (f · i)) :
    hasFamilySizeWithAdvice s α fun i x => Φ i fun g => f (x g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, translated_comp_coordwise (f := fun z => Sum.elim (z ∘ Sum.inl) (f (z ∘ Sum.inr))) hΘ ?_,
    fun i x => r _ _⟩
  rintro (c | i)
  exacts [DependsOnOneCoord.coord3 (Sum.inl c), (hf i).reindex2 Sum.inr]
lemma reindex2 (h : hasFamilySizeWithAdvice s α Φ) (r : ι → κ) : hasFamilySizeWithAdvice s α fun i x => Φ i fun g j => x g (r j) :=
  h.comp (fun z j => z (r j)) fun j => DependsOnOneCoord.coord3 (r j)
lemma mul (h : hasFamilySizeWithAdvice s α Φ) (h' : hasFamilySizeWithAdvice s' α' Ψ) : hasFamilySizeWithAdvice (s + s') (α + α') fun i x => Φ i x * Ψ i x := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  obtain ⟨D', _, domainData, d', hD', hDPrimeSpec, r'⟩ := h'
  refine ⟨D ⊕ D', _, _, fun i g => Sum.elim (d i g) (d' i g), by rw [Fintype.card_sum]; omega,
    translated_mul (translated_comp_coordwise (f := fun z => Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr)) hΘ ?_)
      (translated_comp_coordwise (f := fun z => Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr)) hDPrimeSpec ?_),
    fun i x => congrArg₂ (· * ·) (r i x) (r' i x)⟩
  all_goals rintro (c | j) <;> exact DependsOnOneCoord.coord3 _
lemma abelianProd {J : Type} [Fintype J] {Φ : J → I → (BinaryVector T → ι → F) → LaurentPoly} (h : ∀ j, hasFamilySizeWithAdvice s α (Φ j)) :
    hasFamilySizeWithAdvice (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key (S : Finset J) : hasFamilySizeWithAdvice (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := by
    induction S using Finset.induction_on with
    | empty => exact (compare_of_coordinate_dependence (representable_one (s := 0))).mono (by simp) (by simp) fun _ _ => by simp
    | @insert a S ha ih =>
      exact ((h a).mul ih).mono (by simp [ha, add_mul, add_comm]) (by simp [ha, add_mul, add_comm])
        fun i x => (prod_insert (f := (Φ · i x)) ha).symm
  simpa using key univ
lemma sum2 [Fintype κ] {Φ : I → (BinaryVector T → ι ⊕ κ → F) → LaurentPoly} (h : hasFamilySizeWithAdvice s α Φ) :
    hasFamilySizeWithAdvice (card κ + s) α fun i x => ∑ b : BinaryVector T → κ → F, Φ i fun g => Sum.elim (x g) (b g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, translated_sum_aux (translated_comp_coordwise (f := fun z =>
    Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr))) hΘ ?_),
    fun i x => sum_congr rfl fun b _ => r i _⟩
  rintro (c | i | k) <;> exact DependsOnOneCoord.coord3 _
lemma fix_advice [Fintype κ] {Φ : I → (BinaryVector T → ι ⊕ κ → F) → LaurentPoly} (h : hasFamilySizeWithAdvice s α Φ) (c : I → BinaryVector T → κ → F) :
    hasFamilySizeWithAdvice s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D ⊕ κ, _, _, fun i g => Sum.elim (d i g) (c i g), by rw [Fintype.card_sum]; omega,
    translated_comp_coordwise (f := fun z =>
      Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl ∘ Sum.inr))) hΘ ?_,
    fun i x => r i _⟩
  rintro (a | i | k) <;> exact DependsOnOneCoord.coord3 _
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @hasFamilySizeWithAdvice V _ _ _ s α Φ) : @hasFamilySizeWithAdvice V' _ _ _ s α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := H
  exact ⟨D, _, Θ, d, hD, hasTranslationInvariantSize.lift' h hΘ, r⟩
lemma basis2 [Fintype κ] (ten_pow_eight_le_T : 10 ^ 8 ≤ T) {f : I → (BinaryVector T × κ → F) → LaurentPoly}
    (h : ∀ i, hasPlainSizeBound (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    hasFamilySizeWithAdvice (x * T ^ 4) (x * T ^ 2) fun i (y : BinaryVector T → κ → F) => f i fun p => y p.1 p.2 := by
  have T1 : 100000000 ≤ T := by simpa using ten_pow_eight_le_T
  have := T.lt_two_pow_self
  obtain ⟨D, _, Θ, hD, hΘ, hU⟩ :=
    localization_rule κ T x (T + 2) (by rw [pow_succ, pow_succ]; omega) (by omega)
  choose d hd using fun i => hU (f i) (h i)
  refine ⟨D, _, Θ, d, hD.trans ?_, translated_mono_congr hΘ ?_ fun _ => rfl, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ x * T ^ 2 := by nlinarith [Nat.mul_le_mul_left (x * T) (show 600 ≤ T by omega)]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ x * T ^ 4 := by nlinarith [Nat.mul_le_mul_left (x * T ^ 3) (show 54000000 ≤ T by omega)]
lemma subst_computed_inputs [Fintype κ] (ten_pow_eight_le_T : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ]
    {Φ : I → (BinaryVector T → ι ⊕ κ → F) → LaurentPoly} (H : hasFamilySizeWithAdvice s α Φ)
    (r : μ → ι) (G : I → (BinaryVector T × μ → F) → BinaryVector T × κ → F) (h : ∀ i, hasGraphSizeBound (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : hasFamilySizeWithAdvice (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) := by
  have hp := basis2 (κ := μ ⊕ κ) ten_pow_eight_le_T
    (fun i => reindex_vars (V₀ := Val.empty2) (h i) (Equiv.prodSumDistrib _ _ _).symm)
    (by simpa using h1) h2
  refine (((hp.reindex2 (Sum.map r id)).mul H).sum2).mono (Nat.add_le_add_right (by omega) _) le_rfl
    fun i y => (sum_congr rfl fun b _ => ?_).trans (sum_indicator_eq_mul_right
      (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) fun b => Φ i fun g => Sum.elim (y g) (b g))
  try dsimp only
  congr 1
  exact bool_indicator_congr ⟨fun e => by ext g k; exact congrFun e (g, k), by rintro rfl; rfl⟩
end hasFamilySizeWithAdvice

end
end AuxiliaryTheory.SignedSumProduct
