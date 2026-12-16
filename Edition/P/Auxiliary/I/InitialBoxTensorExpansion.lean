/- Reading edition
Constructs constraint operators on a box tensor, evaluates their product as an indicator
times relation factors, bounds cardinalities, and assembles the initial permutation
expansion for a relation-product function.
-/

module

public import P.Auxiliary.B.BoxTensorVariableSymmetrization
public import P.Auxiliary.I.IteratedContractionTransfer

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l T T' z D₀ degree15 km σ₁ extraDepth : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : BaseFamily l} {val2 : Val}
  {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev initialAssembly (h : ContainsRelationProducts 𝓜 val2) (D₀ degree15 z : ℕ) [Fact (2 ≤ z)] (P : ProductExpansionParams) (p : GadgetParams) (km σ₁ extraDepth : ℕ)
    {ExtraInput : Type} [Fintype ExtraInput] (f : (ExtraInput → LatticeExpression l) → LaurentPoly) : ExpansionContext :=
  ⟨boundedGeneratorFamily h D₀ degree15, ExtraInput, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, extraDepth, f⟩

def boxTensor.constraintOp {A : Type} (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (arg : C → A → BinaryVector T × (Pl ⊕ U))
    (φ : C → (A → F) → LaurentPoly) (t₀ : A) : boxTensor C A Pl U → Bool → (Option A → LatticeExpression l) → LaurentPoly
  | .inl c, false => fun a => indicator2 (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then
      fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma boxTensor.prod_constraintOp {A : Type} [Fintype A] (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T)
    (arg : C → A → BinaryVector T × (Pl ⊕ U)) (φ : C → (A → F) → LaurentPoly) (t₀ : A)
    (a : boxTensor C A Pl U × BinaryVector T' → Option A → LatticeExpression l) :
    ∏ v, ∏ b, boxTensor.constraintOp ε arg φ t₀ v.1 b (a v) =
      indicator2 (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, boxTensor.constraintOp, prod_ite_eq',
    mem_univ, if_true, ite_apply, Pi.one_apply, prod_const_one, mul_one, prod_mul_distrib, prod_boolIndicator]
  rw [mul_comm]
  exact congrArg₂ _ (bool_indicator_congr ⟨fun h c t g => h g (c, t), fun h g ct => h ct.1 ct.2 g⟩) rfl

lemma card_relationInput : card (@RelationInput val2) = val2.a + 3 := by
  simp [RelationInput, add_comm]

lemma exists_copy_reduction (h : ContainsRelationProducts 𝓜 val2) (hm : 2 * 2 ^ l ≤ degree15) (ha : val2.a + 3 ≤ z) {P : ProductExpansionParams} {p : GadgetParams}
    (hV : val2.withinBounds D₀ 0 P.i₀) (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (arg : C → @RelationInput val2 → BinaryVector T × (Pl ⊕ U))
    (rel : C → @LocalRelation val2) {f : (BinaryVector T → Pl → F) → LaurentPoly}
    (hf : ∀ x, f x = ∑ u : BinaryVector T → U → F, ∏ g, ∏ c, @LocalRelation.ev val2 (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (boxTensor C (@RelationInput val2) Pl U)} {ρ : Equiv.Perm (@RelationInput val2)}
    (s1 : ∀ p, boxTensor.variableLabel arg (σ p) = boxTensor.variableLabel arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) →
      ∀ p q, boxTensor.variableLabel arg q = boxTensor.variableLabel arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (TaggedIndex : (Empty → F) → Prop)
    {f' : (Pl × BinaryVector T' → LatticeExpression l) → LaurentPoly}
    (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    HasLocalProductExpansion (initialAssembly h D₀ degree15 z P p km σ₁ extraDepth f') 0 (card (boxTensor C (@RelationInput val2) Pl U × BinaryVector T') * (val2.a + 6))
      TaggedIndex (fun _ => f')
      fun _ (a : boxTensor C (@RelationInput val2) Pl U × BinaryVector T' → Option (@RelationInput val2) → LatticeExpression l) =>
        indicator2 ((∀ p g, a (p, g) none = a (σ p, g + (boxTensor.agreeOff ε arg p - boxTensor.agreeOff ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (boxTensor.liftArgumentPerm ρ p, g) (some r)) := by
  have hz' := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => boxTensor.intStep v i,
    fun v b _ => boxTensor.constraintOp ε arg (fun c => (rel c).ev) (.inl 0) v.1 b,
    by simp [ValueContext.budget, card_relationInput]; omega, by simp [ValueContext.budget]; omega,
    fun _ _ => (CoordPolynomial.const _).mono (by simp [ValueContext.budget]) zero_le',
    fun _ _ => (CoordPolynomial.const _).mono (by simp [ValueContext.budget]) zero_le',
    ?_, ?_, fun _ o => boxTensor.exists_unique_input_slot o, ?_⟩
  · rintro ⟨c | p, g⟩ (_ | _) κ
    · exact IsBoundedGenerator.eq h _ _
    · dsimp only [boxTensor.constraintOp]
      split_ifs
      · exact IsBoundedGenerator.branchSelector h hV hm (rel c.1) some _
      · exact IsBoundedGenerator.one2
    all_goals exact IsBoundedGenerator.one2
  · intro κ _
    refine (sum_le_card_nsmul _ _ (val2.a + 6) fun v _ => ?_).trans (by rw [card_univ, smul_eq_mul])
    unfold countSatisfying
    refine (Nat.add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    simp only [Fintype.card_option, Fintype.card_bool, card_relationInput]
    omega
  · intro κ x
    simp only [hf', hf]
    rw [Fintype.sum_congr _ _ fun u => (boxTensor.prod_shifted_factors_eq ε arg x (fun c => (rel c).ev) (.inl 0) u).symm,
      boxTensor.sum_identify_eq ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, (rel c).ev fun r =>
        a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [prod_mul_distrib, prod_boolIndicator, boxTensor.prod_constraintOp, ← mul_assoc, indicator_mul, mul_right_comm, indicator_mul]
    exact congrArg (· * _) (bool_indicator_congr ⟨fun h => ⟨⟨h.sat, h.own⟩, h.var, h.fac⟩,
      fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩)

lemma card_slot_le {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hU : card U ≤ y) (hC : card C ≤ y) : card (boxTensor C A Pl U) ≤ 2 * card A * y := by
  simp only [boxTensor, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith [mul_le_mul_of_nonneg_right hC (Nat.zero_le (card A)),
    mul_le_mul_of_nonneg_right hA (Nat.zero_le y)]

theorem initial_state (h : ContainsRelationProducts 𝓜 val2) (hm : 2 * 2 ^ l ≤ degree15) (ha : val2.a + 3 ≤ z) {P : ProductExpansionParams} {p : GadgetParams}
    (hV : val2.withinBounds D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D)
    (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (BinaryVector T → Pl → F) → LaurentPoly} (hf : @hasTranslationInvariantSize val2 _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((val2.a + 3) ^ 2 * y * 2 ^ T'))) :
    HasPermutationExpansion (initialAssembly h D₀ degree15 z P p km σ₁ extraDepth fun x : Pl × BinaryVector T' → LatticeExpression l =>
             f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (val2.a + 3) (2 * (val2.a + 3) * y) T' B (B ^ 2) := by
  subst hB
  obtain ⟨U, C, _, _, arg, rel, hU, hC, hf⟩ := hf
  obtain ⟨σ, s1, s2⟩ := exists_fiberwise_cyclic_perm (boxTensor.variableLabel (Pl := Pl) arg)
  obtain ⟨ρ, r2⟩ := exists_perm_invariant_implies_const (@RelationInput val2)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (by simp; omega)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  let en : Fin (val2.a + 3) ≃ @RelationInput val2 := (Fintype.equivFinOfCardEq card_relationInput).symm
  have hX : card (boxTensor C (@RelationInput val2) Pl U) ≤ 2 * (val2.a + 3) * y := by
    have := card_slot_le (A := @RelationInput val2) (by rw [card_relationInput]; omega) hy hP hU hC
    rwa [card_relationInput] at this
  let π' := fun b : Bool => Equiv.prodShear (cond b (boxTensor.liftArgumentPerm ρ) σ)
    fun p => Equiv.addRight (cond b 0 (boxTensor.agreeOff ε arg p - boxTensor.agreeOff ε arg (σ p)))
  let cell : Bool → Fin z → Option (@RelationInput val2) := fun b j =>
    cond b (if hj : j.1 < val2.a + 3 then some (en ⟨j, hj⟩) else none) none
  have hXB : card (boxTensor C (@RelationInput val2) Pl U × BinaryVector T') * (val2.a + 3) ≤
      2 * ((val2.a + 3) ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod, show card (BinaryVector T') = 2 ^ T' by simp]
    nlinarith [Nat.mul_le_mul_right (2 ^ T') hX]
  refine ⟨_, inferInstance, ⟨(.inr none, 0)⟩, fun k => π' (β k),
    card D * card (boxTensor C (@RelationInput val2) Pl U × BinaryVector T') * ((val2.a + 3 : ℕ) : ℝ) ^ 2, ?_,
    ⟨_, inferInstance, Equiv.refl _, hX, fun k => mem_fiberTranslationCentralizer_iff.2 ⟨_,
      fun p => cond (β k) 0 (boxTensor.agreeOff ε arg p - boxTensor.agreeOff ε arg (σ p)),
      fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@RelationInput val2), inferInstance, inferInstance, fun k _ => cell (β k),
      fun k _ _ => cond (β k) (val2.a + 3) 1, nofun, _, by simp, boundedProductExpansion.refl2 _, ?_,
      fun _ _ => IsCheapDecodable.const _,
      fun k _ _ => by show cond _ _ _ ≤ _; cases β k <;> simp, fun ω _ => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_mul_of_pos_right _ (by omega)).trans
      ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul_left _ hXB))
  · refine ((exists_copy_reduction h hm ha hV ε arg rel hf s1 s2 r2 _ fun _ => rfl).mono le_rfl ?_).congr
      fun ω a => bool_indicator_congr ?_
    · refine le_trans ?_ (Nat.mul_le_mul_right _ (show 2 ≤ card D by omega))
      nlinarith
    refine ⟨fun H => ⟨fun p g => ?_, fun p g r => ?_⟩, fun ⟨H1, H2⟩ k ⟨p, g⟩ j hj => ?_⟩
    · obtain ⟨k, hk⟩ := hβ false
      simpa [normalize_permutation_endpoints, hk, cell, π'] using H k (p, g) ⟨0, by show 0 < z; omega⟩ (by simp [hk])
    · obtain ⟨k, hk⟩ := hβ true
      simpa [normalize_permutation_endpoints, hk, cell, π', en] using
        H k (p, g) ⟨(en.symm r).1, by show _ < z; have := (en.symm r).2; omega⟩ (by simp [hk])
    · cases hk : β k
      · simpa [normalize_permutation_endpoints, hk, cell, π'] using H1 p g
      · simp only [hk, cond_true] at hj
        simpa [normalize_permutation_endpoints, hk, cell, π', hj] using H2 p g _
  · have : ∀ k, cond (β k) (val2.a + 3) 1 ≤ val2.a + 3 := fun k => by
      cases β k <;> simp
    exact (sum_le_sum fun k _ => sum_le_sum fun o _ =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (this k)) 2).trans (by simp [mul_assoc])
  · have := Nat.cast_le (α := ℝ).2
      (pow_le_pow_left₀ zero_le' (Nat.mul_le_mul_left (card D) hXB) 2)
    push_cast at this ⊢
    nlinarith [this]
end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
