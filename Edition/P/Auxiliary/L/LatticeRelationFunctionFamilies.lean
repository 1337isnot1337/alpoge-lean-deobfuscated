/- Reading edition
Builds graded Laurent-polynomial families from coordinatewise relation products.
Given 0 < D, val2.Le V, 2^l <= s, and square and shift gadgets on [i0, i0+m), gives
a bounded base family with equality and translation factorizations for D' >= D.
-/

module

public import P.Auxiliary.G.GadgetAvailability
public import P.Auxiliary.W.WeightedNormDenominatorMonotonicity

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

def coordinatewiseRelationProduct (V : Val) (φ : @LocalRelation V) (u : @RelationInput V → BinaryVectorFn l) : LaurentPoly := ∏ p, @LocalRelation.ev V φ fun r => u r p

def ContainsRelationProducts (𝓜 : BaseFamily l) (V : Val) : Prop := ∀ φ : @LocalRelation V, 𝓜.IsShiftInstance (@RelationInput V) (coordinatewiseRelationProduct V φ)

lemma admissible_reindex_shift {𝓜 : BaseFamily l} {f : (Λ → BinaryVectorFn l) → LaurentPoly} (h : 𝓜.IsShiftInstance Λ f) (r : Λ → Option Λ') (t : Λ → BinaryVector l) :
    𝓜.IsShiftInstance Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨k, fun i => (arg i).bind r, fun i => sh i + (arg i).elim 0 t, fun a => (h _).trans ?_⟩
  congr 1
  funext i p
  dsimp only
  cases arg i with
  | none => rfl
  | some j => simp [add_assoc]

lemma base_admissible (𝓜 : BaseFamily l) (k : 𝓜.Index) : 𝓜.IsShiftInstance (𝓜.RelationInput k) (𝓜.base k) := ⟨k, some, fun _ => 0, fun a => by simp⟩

lemma relation_product_cube_input_size (V : Val) (φ : @LocalRelation V) : @hasCubeInputSize V _ l (2 ^ l) (coordinatewiseRelationProduct V φ) := by
  refine ⟨Empty, BinaryVector l, inferInstance, inferInstance, fun p r => .inl (r, p), fun _ => φ, by simp, by simp,
    fun x => ?_⟩
  simp [coordinatewiseRelationProduct]

lemma ContainsRelationProducts.isShiftInstance_indicator {𝓜 : BaseFamily l} {V : Val} (h : ContainsRelationProducts 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.IsShiftInstance Λ fun a => indicator2 (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  have := admissible_reindex_shift (h (.inl fun w => if q (w 0) (w 1) then 1 else 0)) (Sum.elim ![i, j, none] fun _ => none) 0
  convert this using 2 with a
  simp only [coordinatewiseRelationProduct, LocalRelation.ev, ← prod_boolIndicator, Sum.elim_inl, Pi.zero_apply, add_zero]
  refine prod_congr rfl fun p _ => ?_
  by_cases e : q (i.elim 0 a p) (j.elim 0 a p) <;> simp [e]

def IsBoundedGenerator (𝓜 : BaseFamily l) (D toExponent2 i : ℕ) (Λ : Type) (f : (Λ → BinaryVectorFn l) → LaurentPoly) : Prop :=
  (f = 1 ∨ 𝓜.IsShiftInstance Λ f) ∧ (∀ a, VarsInRange 0 i (f a)) ∧ ∀ a, weightedCoeffNorm D (f a) ≤ 2 ^ toExponent2

section
variable {𝓜 : BaseFamily l} {D toExponent2 i : ℕ} {V : Val}
lemma IsBoundedGenerator.reindex2 {f : (Λ → BinaryVectorFn l) → LaurentPoly} (h : IsBoundedGenerator 𝓜 D toExponent2 i Λ f) (r : Λ → Option Λ') :
    IsBoundedGenerator 𝓜 D toExponent2 i Λ' fun a => f fun j => (r j).elim 0 a := by
  refine ⟨h.1.imp (fun e => by rw [e]; rfl) fun h => ?_, fun a => h.2.1 _, fun a => h.2.2 _⟩
  simpa using admissible_reindex_shift h r 0
lemma IsBoundedGenerator.of_isSign {f : (Λ → BinaryVectorFn l) → LaurentPoly} (h : f = 1 ∨ 𝓜.IsShiftInstance Λ f) (hs : ∀ a, IsSign (f a)) : IsBoundedGenerator 𝓜 D toExponent2 i Λ f :=
  ⟨h, fun a => (hs a).varsInRange, fun a => (hs a).norm_le_one.trans (one_le_pow₀ one_le_two)⟩
lemma IsBoundedGenerator.one2 : IsBoundedGenerator 𝓜 D toExponent2 i Λ 1 := .of_isSign (.inl rfl) fun _ => .one2
lemma IsBoundedGenerator.eq (h : ContainsRelationProducts 𝓜 V) (j k : Λ) : IsBoundedGenerator 𝓜 D toExponent2 i Λ fun a => indicator2 (a j = a k) :=
  .of_isSign (.inr (by simpa [funext_iff] using h.isShiftInstance_indicator Eq (some j) (some k))) fun _ => .indicator2 _
lemma IsBoundedGenerator.constantLift (h : ContainsRelationProducts 𝓜 V) (c : LaurentPoly) (hc : c = 0 ∨ c = 1) : IsBoundedGenerator 𝓜 D toExponent2 i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .of_isSign (.inr (by simpa using h.isShiftInstance_indicator (fun _ _ => False) none none)) fun _ => .zero
  · exact .one2
lemma IsBoundedGenerator.mono {i'} {f : (Λ → BinaryVectorFn l) → LaurentPoly} (e : i ≤ i') (h : IsBoundedGenerator 𝓜 D toExponent2 i Λ f) : IsBoundedGenerator 𝓜 D toExponent2 i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma IsBoundedGenerator.of_relationProduct (h : ContainsRelationProducts 𝓜 V) (hV : V.withinBounds D 0 i) (hm : 2 * 2 ^ l ≤ toExponent2) (φ : @LocalRelation V) (r : @RelationInput V → Λ)
    (t : @RelationInput V → BinaryVector l) : IsBoundedGenerator 𝓜 D toExponent2 i Λ fun a => coordinatewiseRelationProduct V φ fun j p => a (r j) (p + t j) :=
  ⟨.inr (admissible_reindex_shift (h φ) (fun j => some (r j)) t),
    fun a => hasSizeBound.varsInRange (relation_product_cube_input_size V φ) hV fun q => a (r q.1) (q.2 + t q.1),
    fun a => (hasSizeBound.norm_le_two_pow (relation_product_cube_input_size V φ) hV fun q => a (r q.1) (q.2 + t q.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma card_lattice_expression_le : card (BinaryVectorFn l) ≤ 2 ^ 2 ^ l := by simp
end

abbrev boundedGeneratorFamily {𝓜 : BaseFamily l} {V : Val} (h : ContainsRelationProducts 𝓜 V) (D toExponent2 : ℕ) : GradedFunctionFamily where
  W := BinaryVectorFn l
  IsAdmissible := IsBoundedGenerator 𝓜 D toExponent2
  reindex2 := IsBoundedGenerator.reindex2
  eq := IsBoundedGenerator.eq h
  constantLift := IsBoundedGenerator.constantLift h
  mono := IsBoundedGenerator.mono
  D := D
  toExponent2 := toExponent2
  lw := 2 ^ l
  varsInRange h := h.2.1
  weightedCoeffNorm_le h := h.2.2
  card := card_lattice_expression_le

section
variable {H G : Type} [Fintype H] [Fintype G] {β ld : ℕ}
abbrev AuxiliaryGeneratorIndex (H : Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × TriState × H
def AuxiliaryGeneratorInput (H G : Type) [Fintype H] (β ld : ℕ) : AuxiliaryGeneratorIndex H → Type
  | .inl k => Bool × Fin 4 ⊕ Fin (sideSharedArity k.1 k.2.1)
  | .inr k => Bool × Fin β ⊕ (Bool × G) × Fin (translationEdgeArity (card H) β ld k.2.1)
instance : ∀ k, Fintype (AuxiliaryGeneratorInput H G β ld k)
  | .inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | .inr _ => inferInstanceAs (Fintype (_ ⊕ _))
def auxiliaryGenerator (A : SideFactorFamily (BinaryVectorFn l)) (B : H → TranslationFactorFamily (BinaryVectorFn l) H G β ld) : ∀ k, (AuxiliaryGeneratorInput H G β ld k → BinaryVectorFn l) → LaurentPoly
  | .inl k => A k.1 k.2.1 k.2.2
  | .inr k => B k.1 k.2.1 k.2.2
lemma card_auxiliary_generator_input_le (k : AuxiliaryGeneratorIndex H) : card (AuxiliaryGeneratorInput H G β ld k) ≤ 16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)) := by
  rcases k with ⟨x, y, w⟩ | ⟨q, s, v⟩
  · show card (Bool × Fin 4 ⊕ Fin (sideSharedArity x y)) ≤ _
    have : sideSharedArity x y ≤ 8 := by revert x y; decide
    simp; omega
  · show card (Bool × Fin β ⊕ (Bool × G) × Fin (translationEdgeArity (card H) β ld s)) ≤ _
    have : translationEdgeArity (card H) β ld s ≤ ld + 1 + 2 * β * card H := by cases s <;> simp [translationEdgeArity]
    have := Nat.mul_le_mul_left (2 * card G) this
    simp; omega

def combinedGeneratorSystem (V : Val) {J : Type} [Fintype J] (A : J → SideFactorFamily (BinaryVectorFn l)) (B : J → H → TranslationFactorFamily (BinaryVectorFn l) H G β ld) : BaseFamily l where
  Index := @LocalRelation V ⊕ J × AuxiliaryGeneratorIndex H
  RelationInput := Sum.elim (fun _ => @RelationInput V) fun k => AuxiliaryGeneratorInput H G β ld k.2
  inputFintype := fun | .inl _ => inferInstanceAs (Fintype (@RelationInput V)) | .inr k => inferInstanceAs (Fintype (AuxiliaryGeneratorInput H G β ld k.2))
  base := fun | .inl φ => coordinatewiseRelationProduct V φ | .inr k => auxiliaryGenerator (A k.1) (B k.1) k.2
end

theorem exists_combined_baseFamily {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ)
    {val2 V : Val} {D i₀ s m : ℕ} {p : GadgetParams} (hD : 0 < D) (hle : val2.Le V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m → @hasSquareGadget V D j p l s ∧ @hasShiftGadget V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : BaseFamily l) (h : ContainsRelationProducts 𝓜 val2), card 𝓜.Index ≤ card (@LocalRelation val2) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.RelationInput k) ≤ val2.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @hasCubeInputSize V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m → HasEqualityFactorization (boundedGeneratorFamily h D' (2 * s)) p j ∧ HasTranslationFactorizations (boundedGeneratorFamily h D' (2 * s)) p j fl β ld := by
  have hg' := fun j : Fin m => hg (i₀ + j) (Nat.le_add_right ..) (by omega)
  choose A a1 a2 using fun j => (hg' j).1
  choose B b1 b2 using fun j => (hg' j).2
  refine ⟨combinedGeneratorSystem val2 A B, fun φ => base_admissible (combinedGeneratorSystem val2 A B) (.inl φ), ?_, ?_, ?_, fun D' hD' j h1 h2 => ?_⟩
  · refine Fintype.card_sum.trans_le (Nat.add_le_add_left ?_ _)
    simp [TriState, sq, mul_comm, mul_assoc]
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin val2.a) ≤ _
      simp; omega
    · exact (card_auxiliary_generator_input_le k.2).trans (Nat.le_add_left ..)
  · rintro (φ | ⟨j, k | k⟩)
    exacts [@of_size_le V _ _ _ _ (hasSizeBound.lift' hle (relation_product_cube_input_size val2 φ)) hs, (a2 j ..).1, (b2 j ..).1]
  · obtain ⟨j, rfl⟩ : ∃ j' : Fin m, j = i₀ + j' := ⟨⟨j - i₀, by omega⟩, by simp; omega⟩
    have key : ∀ k : AuxiliaryGeneratorIndex H, (∀ a, VarsInRange (i₀ + j) (i₀ + j + 1) (auxiliaryGenerator (A j) (B j) k a) ∧
        weightedCoeffNorm D (auxiliaryGenerator (A j) (B j) k a) ≤ 2 ^ (2 * s)) → IsBoundedGenerator (combinedGeneratorSystem val2 A B) D' (2 * s) (i₀ + j + 1) _ (auxiliaryGenerator (A j) (B j) k) :=
      fun k h => ⟨.inr (base_admissible (combinedGeneratorSystem val2 A B) (.inr (j, k))), fun a => (h a).1.mono zero_le le_rfl,
        fun a => (norm_antitone_denominator hD hD' _).trans (h a).2⟩
    exact ⟨⟨A j, (a1 j).imp fun ψ h => ⟨fun x => (h.1 x).mono_denominator hD hD', h.2⟩,
        fun row st side => key (.inl (row, st, side)) (a2 j row st side).2⟩,
      fun q => ⟨B j q, fun x => (b1 j q x).mono_denominator hD hD', fun st v => key (.inr (q, st, v)) (b2 j q st v).2⟩⟩

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
