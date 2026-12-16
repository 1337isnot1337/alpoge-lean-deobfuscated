/- Reading edition
Builds a base family of generator functions from local relation products and auxiliary
square and shift gadgets. Shows the resulting bounded generators form a graded family, and
bounds generator counts and input sizes.
-/

module

public import P.Auxiliary.S.SquareAndShiftGadgetPredicates
public import P.Auxiliary.N.NormMonotoneInDenominator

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

variable {l : ℕ} {Λ Λ' : Type}

def coordinatewiseRelationProduct (V : Val) (φ : @LocalRelation V) (u : @RelationInput V → LatticeExpression l) : LaurentPoly := ∏ p, @LocalRelation.ev V φ fun r => u r p

def ContainsRelationProducts (𝓜 : BaseFamily l) (V : Val) : Prop := ∀ φ : @LocalRelation V, 𝓜.FieldInequalityAt (@RelationInput V) (coordinatewiseRelationProduct V φ)

lemma admissible_reindex_shift {𝓜 : BaseFamily l} {f : (Λ → LatticeExpression l) → LaurentPoly} (h : 𝓜.FieldInequalityAt Λ f) (r : Λ → Option Λ')
    (t : Λ → BinaryVector l) :
    𝓜.FieldInequalityAt Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, hf⟩ := h
  refine ⟨k, fun x => (arg x).bind r, fun x => sh x + (arg x).elim 0 t, fun a => ?_⟩
  simp only [hf]
  congr 1
  funext x p
  cases arg x <;> simp [add_assoc]

lemma base_admissible (𝓜 : BaseFamily l) (k : 𝓜.squareCoords) : 𝓜.FieldInequalityAt (𝓜.RelationInput k) (𝓜.base k) :=
  ⟨k, some, 0, fun a => by simp⟩

lemma relation_product_cube_input_size (V : Val) (φ : @LocalRelation V) : @hasCubeInputSize V _ l (2 ^ l) (coordinatewiseRelationProduct V φ) := by
  letI := V
  refine ⟨Empty, BinaryVector l, inferInstance, inferInstance, fun c t => .inl (t, c), fun _ => φ,
    by simp, by simp, fun x => ?_⟩
  simp [coordinatewiseRelationProduct]

lemma ContainsRelationProducts.eq_zero_of_zsmul_eq_zero {𝓜 : BaseFamily l} {V : Val} (h : ContainsRelationProducts 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.FieldInequalityAt Λ fun a => indicator2 (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  convert admissible_reindex_shift (h (.inl fun w => if q (w 0) (w 1) then 1 else 0))
    (Sum.elim ![i, j, none] fun _ => none) 0 using 2 with a
  simp only [coordinatewiseRelationProduct, LocalRelation.ev, Sum.elim_inl, ← prod_boolIndicator]
  congr 1
  funext p
  split_ifs <;> simp_all

def IsBoundedGenerator (𝓜 : BaseFamily l) (D degree15 i : ℕ) (Λ : Type) (f : (Λ → LatticeExpression l) → LaurentPoly) : Prop :=
  (f = 1 ∨ 𝓜.FieldInequalityAt Λ f) ∧ (∀ a, VarsInRange 0 i (f a)) ∧ ∀ a, norm2 D (f a) ≤ 2 ^ degree15

section
variable {𝓜 : BaseFamily l} {D degree15 i : ℕ} {V : Val}
lemma IsBoundedGenerator.reindex2 {f : (Λ → LatticeExpression l) → LaurentPoly} (h : IsBoundedGenerator 𝓜 D degree15 i Λ f) (r : Λ → Option Λ') :
    IsBoundedGenerator 𝓜 D degree15 i Λ' fun a => f fun j => (r j).elim 0 a :=
  ⟨h.1.imp (fun e => by subst e; rfl) fun h' => by simpa using admissible_reindex_shift h' r 0,
    fun _ => h.2.1 _, fun _ => h.2.2 _⟩
lemma IsBoundedGenerator.of_one_or_height_bound {f : (Λ → LatticeExpression l) → LaurentPoly} (h : f = 1 ∨ 𝓜.FieldInequalityAt Λ f) (hs : ∀ a, IsSign (f a)) :
    IsBoundedGenerator 𝓜 D degree15 i Λ f :=
  ⟨h, fun a => (hs a).varsInRange, fun a => (hs a).norm_from_zero_le.trans (one_le_pow₀ one_le_two)⟩
lemma IsBoundedGenerator.one2 : IsBoundedGenerator 𝓜 D degree15 i Λ 1 := .of_one_or_height_bound (.inl rfl) fun _ => IsSign.one2
lemma IsBoundedGenerator.eq (h : ContainsRelationProducts 𝓜 V) (j k : Λ) : IsBoundedGenerator 𝓜 D degree15 i Λ fun a => indicator2 (a j = a k) :=
  .of_one_or_height_bound (.inr (by simpa [← funext_iff] using h.eq_zero_of_zsmul_eq_zero (· = ·) (some j) (some k))) fun _ => .indicator2 _
lemma IsBoundedGenerator.constantLift (h : ContainsRelationProducts 𝓜 V) (c : LaurentPoly) (hc : c = 0 ∨ c = 1) : IsBoundedGenerator 𝓜 D degree15 i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .of_one_or_height_bound (.inr (by simpa using h.eq_zero_of_zsmul_eq_zero (fun _ _ => False) none none)) fun _ => ⟨0, by simp⟩
  · exact IsBoundedGenerator.one2
lemma IsBoundedGenerator.mono {i'} {f : (Λ → LatticeExpression l) → LaurentPoly} (e : i ≤ i') (h : IsBoundedGenerator 𝓜 D degree15 i Λ f) :
    IsBoundedGenerator 𝓜 D degree15 i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma IsBoundedGenerator.branchSelector (h : ContainsRelationProducts 𝓜 V) (hV : V.withinBounds D 0 i) (hm : 2 * 2 ^ l ≤ degree15) (φ : @LocalRelation V)
    (r : @RelationInput V → Λ) (t : @RelationInput V → BinaryVector l) :
    IsBoundedGenerator 𝓜 D degree15 i Λ fun a => coordinatewiseRelationProduct V φ fun j p => a (r j) (p + t j) := by
  letI := V
  exact ⟨.inr (by simpa using admissible_reindex_shift (h φ) (some ∘ r) t),
    fun a => hasSizeBound.varsInRange (relation_product_cube_input_size V φ) hV fun x => a (r x.1) (x.2 + t x.1),
    fun a => (hasSizeBound.norm_from_zero_le (relation_product_cube_input_size V φ) hV fun x => a (r x.1) (x.2 + t x.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma card_lattice_expression_le : card (LatticeExpression l) ≤ 2 ^ 2 ^ l := by
  simp
end

abbrev boundedGeneratorFamily {𝓜 : BaseFamily l} {V : Val} (h : ContainsRelationProducts 𝓜 V) (D degree15 : ℕ) : GradedFunctionFamily where
  W := LatticeExpression l
  FieldInequalityAt := IsBoundedGenerator 𝓜 D degree15
  reindex2 := IsBoundedGenerator.reindex2
  eq := IsBoundedGenerator.eq h
  constantLift := IsBoundedGenerator.constantLift h
  mono := IsBoundedGenerator.mono
  D := D
  degree15 := degree15
  lw := 2 ^ l
  varsInRange h := h.2.1
  norm2 h := h.2.2
  card := card_lattice_expression_le

section
variable {H G : Type} [Fintype H] [Fintype G] {β ld : ℕ}
abbrev AuxiliaryGeneratorIndex (H : Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × TriState × H
def LinearGroup (H G : Type) [Fintype H] (β ld : ℕ) : AuxiliaryGeneratorIndex H → Type
  | .inl k => Bool × Fin 4 ⊕ Fin (sideSharedArity k.1 k.2.1)
  | .inr k => Bool × Fin β ⊕ (Bool × G) × Fin (translationEdgeArity (card H) β ld k.2.1)
instance : ∀ k, Fintype (LinearGroup H G β ld k)
  | .inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | .inr _ => inferInstanceAs (Fintype (_ ⊕ _))
def auxiliaryGenerator (A : SideFactorFamily (LatticeExpression l)) (B : H → TranslationFactorFamily (LatticeExpression l) H G β ld) : ∀ k, (LinearGroup H G β ld k → LatticeExpression l) → LaurentPoly
  | .inl k => A k.1 k.2.1 k.2.2
  | .inr k => B k.1 k.2.1 k.2.2
lemma card_auxiliary_generator_input_le (k : AuxiliaryGeneratorIndex H) :
    card (LinearGroup H G β ld k) ≤ 16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)) := by
  rcases k with k | k
  · have : ∀ a b, sideSharedArity a b ≤ 8 := by decide
    show card (Bool × Fin 4 ⊕ Fin (sideSharedArity k.1 k.2.1)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_add_right_of_le (by have := this k.1 k.2.1; omega)
  · have : translationEdgeArity (card H) β ld k.2.1 ≤ ld + 1 + 2 * β * card H := by
      cases k.2.1 <;> simp [translationEdgeArity]
    show card (Bool × Fin β ⊕ (Bool × G) × Fin (translationEdgeArity (card H) β ld k.2.1)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith

def combinedGeneratorSystem (V : Val) {J : Type} [Fintype J] (A : J → SideFactorFamily (LatticeExpression l)) (B : J → H → TranslationFactorFamily (LatticeExpression l) H G β ld) :
    BaseFamily l where
  squareCoords := @LocalRelation V ⊕ J × AuxiliaryGeneratorIndex H
  RelationInput := Sum.elim (fun _ => @RelationInput V) fun k => LinearGroup H G β ld k.2
  alpha_add_three_le_two_pow_I_two := fun
    | .inl _ => inferInstanceAs (Fintype (@RelationInput V))
    | .inr k => inferInstanceAs (Fintype (LinearGroup H G β ld k.2))
  base := fun | .inl φ => coordinatewiseRelationProduct V φ | .inr k => auxiliaryGenerator (A k.1) (B k.1) k.2
end

theorem exists_combined_monomial_table {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ)
    {val2 V : Val} {D i₀ s m : ℕ} {p : GadgetParams} (hD : 0 < D) (hle : val2.Le V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m →
      @hasSquareGadget V D j p l s ∧ @hasShiftGadget V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : BaseFamily l) (h : ContainsRelationProducts 𝓜 val2), card 𝓜.squareCoords ≤ card (@LocalRelation val2) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.RelationInput k) ≤ val2.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @hasCubeInputSize V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m →
        HasEqualityFactorization (boundedGeneratorFamily h D' (2 * s)) p j ∧ HasTranslationFactorizations (boundedGeneratorFamily h D' (2 * s)) p j fl β ld := by
  letI := V
  choose hX hR using fun j : Fin m => hg (i₀ + j) (by omega) (by omega)
  choose A hA1 hA2 using hX
  choose B hB1 hBLower2 using hR
  let 𝓜 := combinedGeneratorSystem val2 A B
  have h : ContainsRelationProducts 𝓜 val2 := fun φ => base_admissible 𝓜 (.inl φ)
  have key : ∀ D' ≥ D, ∀ (j : Fin m) (k : AuxiliaryGeneratorIndex H),
      (∀ a, VarsInRange (i₀ + j) (i₀ + j + 1) (auxiliaryGenerator (A j) (B j) k a) ∧
        norm2 D (auxiliaryGenerator (A j) (B j) k a) ≤ 2 ^ (2 * s)) →
      IsBoundedGenerator 𝓜 D' (2 * s) (i₀ + j + 1) _ (auxiliaryGenerator (A j) (B j) k) := fun D' hD' j k hk =>
    ⟨.inr (base_admissible 𝓜 (.inr (j, k))), fun a => (hk a).1.mono (Nat.zero_le _) le_rfl,
      fun a => (norm_antitone_denominator hD hD' _).trans (hk a).2⟩
  refine ⟨𝓜, h, ?_, ?_, ?_, ?_⟩
  · show card (@LocalRelation val2 ⊕ Fin m × AuxiliaryGeneratorIndex H) ≤ _
    simp [TriState, sq]
    ring_nf
    rfl
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin val2.a) ≤ _
      simp
      omega
    · exact (card_auxiliary_generator_input_le k.2).trans (Nat.le_add_left _ _)
  · rintro (φ | ⟨j, (k | k)⟩)
    · exact (hasSizeBound.lift' hle (relation_product_cube_input_size val2 φ)).mono hs fun _ => rfl
    · exact (hA2 j _ _ _).1
    · exact (hBLower2 j _ _ _).1
  · intro D' hD' j h1 h2
    obtain ⟨j, rfl⟩ : ∃ j' : Fin m, j = i₀ + j' := ⟨⟨j - i₀, by omega⟩, by simp; omega⟩
    refine ⟨?_, fun q => ?_⟩
    · obtain ⟨ψ, hPsiPointwise, hPsiSpec⟩ := hA1 j
      exact ⟨A j, ⟨ψ, fun x => (hPsiPointwise x).mono_degree3 hD hD', hPsiSpec⟩, fun row st side =>
        key D' hD' j (.inl (row, st, side)) (hA2 j row st side).2⟩
    · exact ⟨B j q, fun x => (hB1 j q x).mono_degree3 hD hD', fun st v =>
        key D' hD' j (.inr (q, st, v)) (hBLower2 j q st v).2⟩

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
