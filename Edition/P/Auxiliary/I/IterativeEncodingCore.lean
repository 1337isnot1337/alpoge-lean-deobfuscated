/- Reading edition
Defines when a bounded-size encoding with row stores, operators and product expansion
exists, and derives such encodings from iterated state invariants under flatness and
numeric size constraints.
-/

module

public import P.Auxiliary.T.TransferAssembly
public import P.Auxiliary.G.GadgetAvailability
public import P.Auxiliary.W.WeightedNormDenominatorMonotonicity
import P.Auxiliary.I.InitialStateFromRelations
import P.Auxiliary.P.PermutationEdgeEqualityExpansion
import P.Auxiliary.E.ExponentialIterationBudgetEstimates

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

def hasBoundedEncoding {l} (𝓜 : BaseFamily l) (P : ProductExpansionParams) (k σ₁ a I n : ℕ) {BoxInputIndex : Type} [Fintype BoxInputIndex] (f : (BoxInputIndex → LatticeExpression l) → LaurentPoly) : Prop :=
  ∃ (R X Λ C BoxTagIndex : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C) (_ : Fintype BoxTagIndex)
    (st : X → Λ → (R → F) → Option (Option (BoxInputIndex ⊕ BoxTagIndex × Bool))) (op : X → C → (R → F) → (Λ → LatticeExpression l) → LaurentPoly)
    (component2 : R → Option (ℕ × Bool)) (V : (R → F) → (BoxInputIndex → LatticeExpression l) → LaurentPoly), boundedProductExpansion P k f component2 V ∧
    card R ≤ 2 ^ (a * I) * n ∧ card BoxTagIndex ≤ 2 ^ (a * I) * n ∧ 2 ^ I * card X ≤ a * n ∧
    card Λ ≤ 2 ^ (a * I) ∧ card C ≤ 2 ^ (a * I) ∧
    (∀ v i, IsSmallEncodable (a * I) (2 ^ (a * I)) (st v i)) ∧ (∀ v c, IsSmallEncodable (a * I) (2 ^ (a * I)) (op v c)) ∧
    (∀ v c κ, op v c κ = 1 ∨ 𝓜.FieldInequalityAt Λ (op v c κ)) ∧
    (∀ κ, Good σ₁ component2 κ →
      #{p : X × Λ | st p.1 p.2 κ ≠ none} + #{p : X × C | op p.1 p.2 κ ≠ 1} ≤ a * I * n ∧
      2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 κ = some (some (.inr t))} ≤ a * n) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inl o))) ∧
    (∀ κ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) ∧
    ∀ κ x, V κ x = ∑ y : BoxTagIndex → LatticeExpression l, indicator2 (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → LatticeExpression l, indicator2 (∀ i, IsSaturated2 (Sum.elim x fun t => y t.1) (st v i κ) (w i)) * ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop :=
  ∀ (relationArity V : Val) (D i₀ l s I : ℕ) (p : GadgetParams), 0 < D → relationArity.Le V → relationArity.withinBounds D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I → relationArity.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @hasSquareGadget V D j p l s ∧ @hasShiftGadget V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : BaseFamily l, card 𝓜.squareCoords ≤ card (@LocalRelation relationArity) + a * I ∧ (∀ k, card (𝓜.RelationInput k) ≤ relationArity.a + a) ∧
      (∀ k, @hasCubeInputSize V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (Pl : Type) [Fintype Pl] (P : ProductExpansionParams), 1 ≤ y →
        card Pl ≤ y → n = (relationArity.a + 3) ^ 2 * y * 2 ^ T' → (relationArity.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.Frame2.D → P.i₀ = i₀ → P.Frame2.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.Frame2.s ≤ P.h →
        p.AdmissibleScale P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (BinaryVector T → Pl → F) → LaurentPoly, @hasTranslationInvariantSize relationArity _ _ y f → hasBoundedEncoding 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × BinaryVector T' → LatticeExpression l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma productExpansion_extend_of_flat {p : ProductExpansionParams} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → LaurentPoly}
    {component2 : R → Option (ℕ × Bool)} {V : (R → F) → X → LaurentPoly} (H : boundedProductExpansion p k f component2 V) (he : ∀ κ x, VarsInRange 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.Frame2.Flat p.i₀ (p.i₀ + (k + k')) p.h) : boundedProductExpansion p (k + k') f component2 V := by
  induction k' with
  | zero => exact H
  | succ n ih =>
    exact (ih ⟨hF.1, hF.2.1, fun j h1 h2 => hF.2.2 j h1 (by omega)⟩).nodeEntropy hF fun κ x => (he κ x).mono le_rfl (by omega)

private lemma encoding_of_state {l D₀ normExponent z k k' km σ₁ sigmaTwo nR N K hSymm s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : BaseFamily l} {relationArity : Val}
    {h : ContainsRelationProducts 𝓜 relationArity} {BoxInputIndex D : Type} [Fintype BoxInputIndex] [Fintype D] {Γ : ValueContext (Fin z) z} {P : ProductExpansionParams} {p : GadgetParams}
    {f : (BoxInputIndex → LatticeExpression l) → LaurentPoly}
    (H : HasPermutationExpansion ⟨boundedGeneratorFamily h D₀ normExponent, BoxInputIndex, z, Γ, P, p, k, km, σ₁, sigmaTwo, f⟩ 0 D nR N K hSymm s (B / 2 ^ I) ((B' / 2 ^ I) ^ 2))
    (hF : P.Frame2.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n) (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)) (h5 : N + 4 * B' ≤ a * I * n)
    (h6 : 2 * B' ≤ a * n) : hasBoundedEncoding 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, a1, -, ⟨R, Λ, _, _, cl, m, component2, V, a2, hR, ⟨C, _, st, op, b1, b2, first_index_card_le_two_pow_T, first_construction_cost_le_size, first_size_le_two_pow_T, hFirstBound, hSecondBound, hBBound3⟩,
    a3, -, hMulLeftLe⟩, hMulRightLe⟩ := H
  dsimp only at *
  have c0 : Γ.budget 0 = Γ.S + 1 := by simp [ValueContext.budget]
  have finiteness_branch_of_auxiliary_results : Γ.budget 0 ≤ 2 ^ (a * I) := by omega
  have slotLabels : z ^ (0 + 2) ≤ 2 ^ (a * I) := le_of_add_le_right h4
  have c1 : 2 ^ I * card X ≤ B := by
    rw [le_div_iff₀' (by positivity)] at a1
    exact_mod_cast a1
  have c2 : ∀ κ, Good σ₁ component2 κ → 2 ^ I * ∑ k, ∑ o, m k o κ ≤ B' := fun κ hκ =>
    scaled_sum_le_of_sum_sq_le (hMulLeftLe κ hκ) (by exact_mod_cast hMulRightLe)
  have he : ∀ κ x, VarsInRange 0 (P.i₀ + k) (V κ x) := fun κ x => hBBound3 κ x ▸ VarsInRange.sum2 fun a _ =>
    (VarsInRange.abelianProd fun v _ => (IsSign.indicator2 _).f670928.mul (VarsInRange.abelianProd fun j _ => (first_size_le_two_pow_T v j κ).2.1 _)).mul (IsSign.indicator2 _).f670928
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => PermutationEdgeExpansion.extendedSlotState π (m · · κ) (st · · κ) v i,
    fun v j κ => PermutationEdgeExpansion.extendedLocalFactor π cl (m · · κ) (op · · κ) v j, component2, V, productExpansion_extend_of_flat hR he k' hF, a2.trans h1, le_trans ?_ h2,
    c1.trans h3, by simp; omega, by simp; omega, ?_, ?_, ?_, fun κ hκ => ⟨?_, ?_⟩,
    fun κ o => PermutationEdgeExpansion.original_slot_unique _ _ _ (hSecondBound κ o), fun κ t => PermutationEdgeExpansion.edge_unique_endpoints_or_absent .., fun κ x => (hBBound3 κ x).trans ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    gcongr
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans c1
  · rintro v (i | i)
    exacts [(CoordPolynomial.map (first_index_card_le_two_pow_T v i) (Option.map (·.map Sum.inl))).of_power_of_two_bounds finiteness_branch_of_auxiliary_results finiteness_branch_of_auxiliary_results,
      (CoordPolynomial.map (a3 ..) (PermutationEdgeExpansion.edgeSlotState π BoxInputIndex v i)).of_power_of_two_bounds slotLabels finiteness_branch_of_auxiliary_results]
  · rintro v (i | i)
    exacts [(CoordPolynomial.map (first_construction_cost_le_size v i) fun f (w : _ ⊕ _ → _) => f fun i => w (.inl i)).of_power_of_two_bounds finiteness_branch_of_auxiliary_results finiteness_branch_of_auxiliary_results,
      (CoordPolynomial.map (a3 ..) (PermutationEdgeExpansion.edgeEqualityFactor cl (LatticeExpression l) i)).of_power_of_two_bounds slotLabels finiteness_branch_of_auxiliary_results]
  · rintro v (i | i) κ
    · exact ((first_size_le_two_pow_T v i κ).reindex2 fun j => some (Sum.inl j)).1
    · simp only [PermutationEdgeExpansion.extendedLocalFactor, PermutationEdgeExpansion.edgeEqualityFactor, Sum.elim_inr]
      split_ifs
      exacts [(IsBoundedGenerator.eq (D := D₀) (normExponent := normExponent) (i := 0) h ..).1, .inl rfl]
  · have k1_2 := (Nat.le_mul_of_pos_left _ (by positivity)).trans (c2 κ hκ)
    have k2 := PermutationEdgeExpansion.extended_state_factor_count_le π cl (m · · κ) (st · · κ) (op · · κ)
    have hLower8 := hFirstBound κ hκ
    rw [← count_eq_card_filter, ← count_eq_card_filter]
    exact k2.trans (by omega)
  · rw [← count_eq_card_filter]
    refine (Nat.mul_le_mul_left _ (PermutationEdgeExpansion.edge_slot_count_le π (m · · κ) (st · · κ))).trans ?_
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 2 (c2 κ hκ)).trans h6
  · exact PermutationEdgeExpansion.value2 π cl (m · · κ) (st · · κ) (op · · κ) x

private lemma gradedRepresentative {hyp : GradedFunctionFamily → GadgetParams → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ} (hD : 4 ≤ card D)
    (h : IteratedContraction hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a) (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : BaseFamily l} {relationArity : Val} (hM : ContainsRelationProducts 𝓜 relationArity) {p : GadgetParams} {P : ProductExpansionParams}
    (hV : relationArity.withinBounds P.Frame2.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : relationArity.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (boundedGeneratorFamily hM P.Frame2.D (2 * s)) p j) {T' T y n σ₁ : ℕ}
    (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (relationArity.a + 3) ^ 2 * y * 2 ^ T') (hT : (relationArity.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.Frame2.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.Frame2.s ≤ P.h)
    (hp : p.AdmissibleScale P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (BinaryVector T → Pl → F) → LaurentPoly} (hφ : @hasTranslationInvariantSize relationArity _ _ y φ) :
    hasBoundedEncoding 𝓜 P ((e + 1) * I) σ₁ a I n fun x : Pl × BinaryVector T' → LatticeExpression l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  obtain ⟨z, S⟩ : ∃ z, TranscendenceBasisAlgSize c (card D) a I z := ⟨_, intermediate_bounds_of_final_bound hI a1⟩
  have : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hs'⟩ := width_params_exist a3 (Nat.le_add_left ..) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have scale : ∀ {t u}, t ≤ 2 ^ (a * I) → u = t * n → u ≤ 2 ^ (a * I) * n := fun h e =>
    e.trans_le (Nat.mul_le_mul_right _ h)
  have prodB : 0 + c * I * B * z ≤ 2 ^ (a * I) * n := scale S.index (by rw [hB]; ring)
  have b1 : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := scale S.cells (by rw [hB]; ring)
  have b2 : c * 2 ^ I * (z * σ₁) ≤ B :=
    calc c * 2 ^ I * (z * σ₁) = c * 2 ^ I * z * σ₁ := by ring
      _ ≤ n := (Nat.mul_le_mul_right _ S.activeBoolBitCount).trans hσ
      _ ≤ B := by rw [hB]; nlinarith
  have first_index_card_le_two_pow_T : card D * (B * z) ≤ 2 ^ (a * I) * n := scale S.tags (by rw [hB]; ring)
  have hRewrite7 : (e + 1) * I = 0 + e * I + I := by ring
  obtain ⟨Γ, hΓ, H⟩ := h I (initialAssembly hM P.Frame2.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _) _ _ _ _ s' B
    ⟨rfl, hF, hc, hp⟩ hg (hRewrite7.ge.trans' (Nat.le_add_right ..)) (S.load _ hα) hs' prodB b1 b2
    (initial_state hM (Nat.mul_le_mul_left 2 hs) (hα.trans S.arity) hV hD ε hy hP hφ (hn ▸ hB))
  have first_construction_cost_le_size : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I) := le_trans (by gcongr) S.last
  rw [← Nat.cast_mul] at H
  rw [hRewrite7] at hF ⊢
  have hB' : B = card D * 2 * n := by rw [hB]; ring
  refine encoding_of_state (h := hM) H hF prodB first_index_card_le_two_pow_T ?_ first_construction_cost_le_size ?_ ?_
  all_goals
    rw [hB']
    generalize card D * 2 = d at a2
  · exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (by omega)).trans a2)
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a2))
    linarith [Nat.mul_le_mul_left (d * n) hI, Nat.mul_le_mul_left (c * (d * n)) hI]
  · refine le_trans ?_ (Nat.mul_le_mul_right _ a2)
    rw [mul_assoc, add_mul, mul_assoc]
    omega

theorem normalize_with_positions (hR : PermutationContractionExistence) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (BinaryVector k))
    (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, h⟩ := hR C
  refine ⟨n, k₀, fun k hk G _ fl β ld g1 g2 hComp10 hComp11 => ?_⟩
  obtain ⟨D, _, c, f, e, hD, h⟩ := h k hk G fl β ld g1 g2 hComp10 hComp11
  obtain ⟨a, a1, a2, a3, hMulLeftLe, hMulRightLe⟩ : ∃ a, (c + 3) * (2 * c + 2 * card D + 20) ≤ a ∧ (5 * c + 1) * (card D * 2) ≤ a ∧
      c + f + 1 ≤ a ∧ (e + 1) * (16 + 3 * card (BinaryVector k) ^ 2) ≤ a ∧
      16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (BinaryVector k))) ≤ a := by
    have key : ∀ t₁ t₂ t₃ t₄ t₅ : ℕ, ∃ a, t₁ ≤ a ∧ t₂ ≤ a ∧ t₃ ≤ a ∧ t₄ ≤ a ∧ t₅ ≤ a := fun t₁ t₂ t₃ t₄ t₅ =>
      ⟨t₁ + t₂ + t₃ + t₄ + t₅, by omega⟩
    exact key ..
  refine ⟨a, e + 1, by omega, by omega, fun relationArity V D₀ i₀ l s I p hDAux hle hV hs hI hα hg => ?_⟩
  obtain ⟨𝓜, hM, m1, rho_inv_mul_rho, hBound2_2, hMul2⟩ := exists_combined_monomial_table fl β ld hDAux hle hs hg
  refine ⟨𝓜, m1.trans (Nat.add_le_add_left ?_ _), fun k => (rho_inv_mul_rho k).trans (Nat.add_le_add_left hMulRightLe _), hBound2_2, ?_⟩
  · rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ hMulLeftLe
  rintro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ hDBound3 rfl hF hc hp φ hφ
  exact gradedRepresentative hD h a1 a2 (by omega) hM
    (fun t => ⟨(hV t).1, (hV t).2.1, fun v => ((hV t).2.2 v).trans (Nat.cast_le.2 hDBound3)⟩) hs hI hα (hMul2 _ hDBound3) ε hy hP
    hn hT hσ hF hc hp hφ

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
