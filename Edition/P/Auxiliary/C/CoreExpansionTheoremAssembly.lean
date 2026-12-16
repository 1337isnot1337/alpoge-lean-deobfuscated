/- Reading edition
Defines bounded encodings of functions through expansions and a core property for given
gadget parameters. Combines iteration bounds and parameter feasibility to show that
suitable constants exist in all large dimensions.
-/

module

public import P.Auxiliary.I.IteratedContractionTransfer
public import P.Auxiliary.S.SquareAndShiftGadgetPredicates
public import P.Auxiliary.N.NormMonotoneInDenominator
import P.Auxiliary.I.InitialBoxTensorExpansion
import P.Auxiliary.P.PermutationEdgeExtendedStates
import P.Auxiliary.P.ParameterFeasibilityForIteration

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def hasBoundedEncoding {l} (𝓜 : BaseFamily l) (P : ProductExpansionParams) (k σ₁ a I n : ℕ) {ExtraInput : Type} [Fintype ExtraInput]
    (f : (ExtraInput → LatticeExpression l) → LaurentPoly) : Prop :=
  ∃ (R X Λ C ExtraIndex : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C)
    (_ : Fintype ExtraIndex)
    (st : X → Λ → (R → F) → Option (Option (ExtraInput ⊕ ExtraIndex × Bool)))
    (op : X → C → (R → F) → (Λ → LatticeExpression l) → LaurentPoly)
    (component2 : R → Option (ℕ × Bool)) (V : (R → F) → (ExtraInput → LatticeExpression l) → LaurentPoly), boundedProductExpansion P k f component2 V ∧
    card R ≤ 2 ^ (a * I) * n ∧ card ExtraIndex ≤ 2 ^ (a * I) * n ∧ 2 ^ I * card X ≤ a * n ∧
    card Λ ≤ 2 ^ (a * I) ∧ card C ≤ 2 ^ (a * I) ∧
    (∀ v i, IsSmallEncodable (a * I) (2 ^ (a * I)) (st v i)) ∧ (∀ v c, IsSmallEncodable (a * I) (2 ^ (a * I)) (op v c)) ∧
    (∀ v c κ, op v c κ = 1 ∨ 𝓜.FieldInequalityAt Λ (op v c κ)) ∧
    (∀ κ, Good σ₁ component2 κ →
      #{p : X × Λ | st p.1 p.2 κ ≠ none} + #{p : X × C | op p.1 p.2 κ ≠ 1} ≤ a * I * n ∧
      2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 κ = some (some (.inr t))} ≤ a * n) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inl o))) ∧
    (∀ κ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) ∧
    ∀ κ x, V κ x = ∑ y : ExtraIndex → LatticeExpression l,
      indicator2 (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → LatticeExpression l, indicator2 (∀ i, IsSaturated2 (Sum.elim x fun t => y t.1) (st v i κ) (w i)) *
        ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop :=
  ∀ (val2 V : Val) (D i₀ l s I : ℕ) (p : GadgetParams), 0 < D → val2.Le V → val2.withinBounds D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I →
      val2.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @hasSquareGadget V D j p l s ∧ @hasShiftGadget V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : BaseFamily l, card 𝓜.squareCoords ≤ card (@LocalRelation val2) + a * I ∧ (∀ k, card (𝓜.RelationInput k) ≤ val2.a + a) ∧
      (∀ k, @hasCubeInputSize V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (Pl : Type) [Fintype Pl] (P : ProductExpansionParams),
        1 ≤ y →
        card Pl ≤ y → n = (val2.a + 3) ^ 2 * y * 2 ^ T' → (val2.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.Frame2.D → P.i₀ = i₀ → P.Frame2.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.Frame2.s ≤ P.h →
        p.AdmissibleScale P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (BinaryVector T → Pl → F) → LaurentPoly, @hasTranslationInvariantSize val2 _ _ y f → hasBoundedEncoding 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × BinaryVector T' → LatticeExpression l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma productExpansion_extend_of_flat {p : ProductExpansionParams} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → LaurentPoly}
    {component2 : R → Option (ℕ × Bool)} {V : (R → F) → X → LaurentPoly} (H : boundedProductExpansion p k f component2 V)
    (he : ∀ κ x, VarsInRange 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.Frame2.Flat p.i₀ (p.i₀ + (k + k')) p.h) : boundedProductExpansion p (k + k') f component2 V := by
  induction k' with
  | zero => exact H
  | succ k' ih =>
    exact (ih (hF.sub2 le_rfl (by omega) (by omega))).trivial_extension2 (hF.sub2 le_rfl (by omega) (by omega))
      fun κ x => (he κ x).mono le_rfl (by omega)

private lemma encoding_of_state {l D₀ degree15 z k k' km σ₁ extraDepth nR N K level4 s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : BaseFamily l}
    {val2 : Val}
    {h : ContainsRelationProducts 𝓜 val2} {ExtraInput D : Type} [Fintype ExtraInput] [Fintype D] {Γ : ValueContext (Fin z) z} {P : ProductExpansionParams}
    {p : GadgetParams}
    {f : (ExtraInput → LatticeExpression l) → LaurentPoly}
    (H : HasPermutationExpansion ⟨boundedGeneratorFamily h D₀ degree15, ExtraInput, z, Γ, P, p, k, km, σ₁, extraDepth, f⟩ 0 D nR N K level4 s (B / 2 ^ I)
      ((B' / 2 ^ I) ^ 2))
    (hF : P.Frame2.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n)
    (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I))
    (h5 : N + 4 * B' ≤ a * I * n)
    (h6 : 2 * B' ≤ a * n) : hasBoundedEncoding 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, hX, -, ⟨R, Λ, _, _, cl, m, component2, V, hR, hLambda,
    ⟨C, _, st, op, hΛ, hC, hst, hab2, hBound27, hN, hPerSlot, hV⟩, hm, -, hΨ⟩, hOuterCond⟩ := H
  have hBudgetZero : Γ.budget 0 = Γ.S + 1 := by simp [ValueContext.budget]
  rw [hBudgetZero] at hΛ hC
  rw [le_div_iff₀ (by positivity)] at hX
  have hX2 : 2 ^ I * card X ≤ B := by exact_mod_cast (by linarith : (2 ^ I * card X : ℝ) ≤ B)
  have hs0 : Γ.budget 0 ≤ 2 ^ (a * I) := by omega
  have hz2 : z ^ 2 ≤ 2 ^ (a * I) := by omega
  have he : ∀ κ x, VarsInRange 0 (P.i₀ + k) (V κ x) := fun κ x => by
    rw [hV]
    exact VarsInRange.sum2 fun a _ => (VarsInRange.abelianProd fun v _ => (IsSign.indicator2 _).varsInRange.mul
      (VarsInRange.abelianProd fun j _ => (show IsBoundedGenerator 𝓜 D₀ degree15 _ _ _ from hBound27 v j κ).2.1 _)).mul (IsSign.indicator2 _).varsInRange
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance,
      inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => Coloring2.extendedSlotState π (m · · κ) (st · · κ) v i,
    fun v c κ => Coloring2.extendedLocalFactor π cl (m · · κ) (op · · κ) v c, component2, V, productExpansion_extend_of_flat hLambda he k' hF,
    hR.trans h1,
    by simpa using (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right z
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hX2))).trans h2, hX2.trans h3,
    by simp; omega, by simp; omega, ?_, ?_, ?_, ?_, fun κ o => Coloring2.original_slot_unique _ _ _ (hPerSlot κ o),
    fun κ t => Coloring2.edge_unique_endpoints_or_absent _ _ _ t, fun κ x => (hV κ x).trans (Coloring2.value2 ..)⟩
  · rintro v (i | i)
    exacts [((hst v i).map fun o => o.map (·.map Sum.inl)).of_power_of_two_bounds hs0 hs0,
      ((hm i.1 _).map (Coloring2.edgeSlotState π ExtraInput v i)).of_power_of_two_bounds hz2 hs0]
  · rintro v (j | i)
    exacts [((hab2 v j).map fun g (w : Λ ⊕ D × Bool × Fin z → LatticeExpression l) => g (w ∘ Sum.inl)).of_power_of_two_bounds hs0 hs0,
        ((hm i.1 _).map (Coloring2.edgeEqualityFactor cl (LatticeExpression l) i)).of_power_of_two_bounds hz2 hs0]
  · rintro v (j | i) κ
    exacts [(IsBoundedGenerator.reindex2 (show IsBoundedGenerator 𝓜 D₀ degree15 _ _ _ from hBound27 v j κ)
      fun i => some (Sum.inl i : Λ ⊕ D × Bool × Fin z)).1, by
      show Coloring2.edgeEqualityFactor cl (LatticeExpression l) i _ = 1 ∨ 𝓜.FieldInequalityAt _ (Coloring2.edgeEqualityFactor cl (LatticeExpression l) i _)
      unfold Coloring2.edgeEqualityFactor; split_ifs
      exacts [(IsBoundedGenerator.eq (D := 0) (degree15 := 0) (i := 0) h _ _).1, .inl rfl]]
  · intro κ hκ
    have hl := scaled_sum_le_of_sum_sq_le (hΨ κ hκ) hOuterCond
    have c1 := Coloring2.extended_state_factor_count_le (z := z) π cl (m · · κ) (st · · κ) (op · · κ)
    have c2 := Coloring2.edge_slot_count_le (z := z) π (m · · κ) (st · · κ)
    rw [count_eq_card_filter, count_eq_card_filter] at c1
    rw [count_eq_card_filter] at c2
    refine ⟨(c1.trans (Nat.add_le_add (hN κ hκ) (Nat.mul_le_mul_left 4
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hl)))).trans h5, ?_⟩
    convert (Nat.mul_le_mul_left (2 ^ I) c2).trans
      (by rw [mul_left_comm]; omega : 2 ^ I * (2 * ∑ k, ∑ o, m k o κ) ≤ a * n)

private lemma expansion_of_translation_invariant_size {hyp : GradedFunctionFamily → GadgetParams → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ}
    (hD : 4 ≤ card D)
    (h : IteratedContraction hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a)
    (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : BaseFamily l} {val2 : Val} (hM : ContainsRelationProducts 𝓜 val2) {p : GadgetParams} {P : ProductExpansionParams}
    (hV : val2.withinBounds P.Frame2.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : val2.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (boundedGeneratorFamily hM P.Frame2.D (2 * s)) p j)
    {T' T y n σ₁ : ℕ}
    (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (val2.a + 3) ^ 2 * y * 2 ^ T') (hT : (val2.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T')
    (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.Frame2.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.Frame2.s ≤ P.h)
    (hp : p.AdmissibleScale P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (BinaryVector T → Pl → F) → LaurentPoly}
    (hφ : @hasTranslationInvariantSize val2 _ _ y φ) :
    hasBoundedEncoding 𝓜 P ((e + 1) * I) σ₁ a I n
      fun x : Pl × BinaryVector T' → LatticeExpression l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  have S := power_of_two_bounds (d := card D) hI a1
  generalize 2 ^ ((c + 3) * I) = z at S
  haveI : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hY⟩ := width_params_exist (α := val2.a + 3) a3 (by omega) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have f1 : c * I * B * z ≤ 2 ^ (a * I) * n := by rw [hB]; linarith [Nat.mul_le_mul_right n S.index]
  have f2 : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := by
    rw [hB]; linarith [Nat.mul_le_mul_right n S.cells]
  have hScaledSigmaLeB : c * 2 ^ I * (z * σ₁) ≤ B := by
    rw [hB]; linarith [Nat.mul_le_mul_right σ₁ S.activeBoolBitCount, Nat.mul_le_mul_right (2 * n) hD]
  have hCardDMulBzLe : card D * (B * z) ≤ 2 ^ (a * I) * n := by
    rw [hB]; linarith [Nat.mul_le_mul_right n S.tags]
  have hWeightedBLeAN : (5 * c + 1) * B ≤ a * n := by rw [hB]; linarith [Nat.mul_le_mul_right n a2]
  obtain ⟨Γ, hΓ, H⟩ := h I (initialAssembly hM P.Frame2.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _)
    _ _ _ _ _ _
    ⟨rfl, hF, hc, hp⟩ hg (show 0 + e * I ≤ (e + 1) * I by rw [Nat.succ_mul]; omega) (S.load _ hα) hY
    ((zero_add _).trans_le f1) f2 hScaledSigmaLeB (initial_state hM (by omega) (hα.trans S.arity) hV hD ε hy hP hφ
      (by rw [hB, hn]))
  rw [← Nat.cast_mul] at H
  have key : B + c * I * B + 4 * (c * B) ≤ (5 * c + 1) * B * I := by
    obtain ⟨I', rfl⟩ : ∃ I', I = I' + 1 := ⟨I - 1, by omega⟩
    linarith [Nat.zero_le (c * I' * B), Nat.zero_le (I' * B)]
  rw [show (e + 1) * I = 0 + e * I + I by ring] at hF ⊢
  exact encoding_of_state (h := hM) (z := z) (k' := I) (B' := c * B) H hF ((zero_add _).trans_le f1) hCardDMulBzLe
    (by linarith [Nat.zero_le (c * B)])
    ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hΓ _) _) _).trans S.last)
    (key.trans (by linarith [Nat.mul_le_mul_right I hWeightedBLeAN])) (by linarith [Nat.zero_le (c * B)])

theorem exists_core_of_permutationContraction (hR : PermutationContractionExistence) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G]
    (fl : G → Equiv.Perm (BinaryVector k)) (β ld : ℕ),
    0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, hk⟩ := hR C
  refine ⟨n, k₀, fun k hk₀ G _ fl β ld hG hFl hβ hLd => ?_⟩
  obtain ⟨D, _, c, f, e, hD, hS⟩ := hk k hk₀ G fl β ld hG hFl hβ hLd
  refine ⟨(c + 3) * (2 * c + 2 * card D + 20) + (5 * c + 1) * (card D * 2) + (c + f) +
      (e + 1) * (16 + 3 * card (BinaryVector k) ^ 2) +
      (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (BinaryVector k)))),
    e + 1, Nat.one_le_iff_ne_zero.2 (by positivity), by omega, ?_⟩
  intro val2 V D₀ i₀ l s I p hP2 hle hLengthCond hs hI hα hg
  obtain ⟨𝓜, hM, h1, h2, h3, h4⟩ := exists_combined_monomial_table fl β ld hP2 hle hs hg
  refine ⟨𝓜, h1.trans (Nat.add_le_add_left ?_ _), fun k => (h2 k).trans (by omega), h3, ?_⟩
  · rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (by omega)
  intro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ hEpsilon hi hF hc hp φ hφ
  subst hi
  exact expansion_of_translation_invariant_size hD hS (by omega) (by omega) (by omega) hM
    (fun t => ⟨(hLengthCond t).1, (hLengthCond t).2.1, fun v => ((hLengthCond t).2.2 v).trans (by exact_mod_cast hEpsilon)⟩)
    hs hI hα
    (h4 _ hEpsilon) ε hy hP hn hT hσ hF hc hp hφ

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
