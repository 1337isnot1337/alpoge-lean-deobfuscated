/- Reading edition
Constructs graded function families from coordinatewise products of local relations and
additional generators, with explicit bounds on generator counts, arities, and cube input
sizes.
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

def coordinatewiseRelationProduct (V : Val) (φ : @LocalRelation V) (u : @RelationInput V → LatticeExpression l) : LaurentPoly := ∏ p, @LocalRelation.ev V φ fun r => u r p

def ContainsRelationProducts (𝓜 : BaseFamily l) (V : Val) : Prop := ∀ φ : @LocalRelation V, 𝓜.FieldInequalityAt (@RelationInput V) (coordinatewiseRelationProduct V φ)

lemma admissible_reindex_shift {𝓜 : BaseFamily l} {f : (Λ → LatticeExpression l) → LaurentPoly} (h : 𝓜.FieldInequalityAt Λ f) (r : Λ → Option Λ') (t : Λ → BinaryVector l) :
    𝓜.FieldInequalityAt Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨k, fun i => (arg i).bind r, fun i => sh i + (arg i).elim 0 t, fun a => (h _).trans ?_⟩
  congr 1
  funext i p
  dsimp only
  cases arg i with
  | none => rfl
  | some j => simp [add_assoc]

lemma base_admissible (𝓜 : BaseFamily l) (k : 𝓜.squareCoords) : 𝓜.FieldInequalityAt (𝓜.RelationInput k) (𝓜.base k) := ⟨k, some, fun _ => 0, fun a => by simp⟩

lemma relation_product_cube_input_size (V : Val) (φ : @LocalRelation V) : @hasCubeInputSize V _ l (2 ^ l) (coordinatewiseRelationProduct V φ) := by
  refine ⟨Empty, BinaryVector l, inferInstance, inferInstance, fun p r => .inl (r, p), fun _ => φ, by simp, by simp,
    fun x => ?_⟩
  simp [coordinatewiseRelationProduct]

lemma ContainsRelationProducts.eq_zero_of_zsmul_eq_zero {𝓜 : BaseFamily l} {V : Val} (h : ContainsRelationProducts 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.FieldInequalityAt Λ fun a => indicator2 (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  have := admissible_reindex_shift (h (.inl fun w => if q (w 0) (w 1) then 1 else 0)) (Sum.elim ![i, j, none] fun _ => none) 0
  convert this using 2 with a
  simp only [coordinatewiseRelationProduct, LocalRelation.ev, ← prod_boolIndicator, Sum.elim_inl, Pi.zero_apply, add_zero]
  refine prod_congr rfl fun p _ => ?_
  by_cases e : q (i.elim 0 a p) (j.elim 0 a p) <;> simp [e]

def IsBoundedGenerator (𝓜 : BaseFamily l) (D normExponent i : ℕ) (Λ : Type) (f : (Λ → LatticeExpression l) → LaurentPoly) : Prop :=
  (f = 1 ∨ 𝓜.FieldInequalityAt Λ f) ∧ (∀ a, VarsInRange 0 i (f a)) ∧ ∀ a, norm2 D (f a) ≤ 2 ^ normExponent

section
variable {𝓜 : BaseFamily l} {D normExponent i : ℕ} {V : Val}
lemma IsBoundedGenerator.reindex2 {f : (Λ → LatticeExpression l) → LaurentPoly} (h : IsBoundedGenerator 𝓜 D normExponent i Λ f) (r : Λ → Option Λ') :
    IsBoundedGenerator 𝓜 D normExponent i Λ' fun a => f fun j => (r j).elim 0 a := by
  refine ⟨h.1.imp (fun e => by rw [e]; rfl) fun h => ?_, fun a => h.2.1 _, fun a => h.2.2 _⟩
  simpa using admissible_reindex_shift h r 0
lemma IsBoundedGenerator.reindex_mul_scalar {f : (Λ → LatticeExpression l) → LaurentPoly} (h : f = 1 ∨ 𝓜.FieldInequalityAt Λ f) (hs : ∀ a, IsSign (f a)) : IsBoundedGenerator 𝓜 D normExponent i Λ f :=
  ⟨h, fun a => (hs a).f670928, fun a => (hs a).norm_le_of_boundedBy.trans (one_le_pow₀ one_le_two)⟩
lemma IsBoundedGenerator.one2 : IsBoundedGenerator 𝓜 D normExponent i Λ 1 := .reindex_mul_scalar (.inl rfl) fun _ => .one2
lemma IsBoundedGenerator.eq (h : ContainsRelationProducts 𝓜 V) (j k : Λ) : IsBoundedGenerator 𝓜 D normExponent i Λ fun a => indicator2 (a j = a k) :=
  .reindex_mul_scalar (.inr (by simpa [funext_iff] using h.eq_zero_of_zsmul_eq_zero Eq (some j) (some k))) fun _ => .indicator2 _
lemma IsBoundedGenerator.constantLift (h : ContainsRelationProducts 𝓜 V) (c : LaurentPoly) (hc : c = 0 ∨ c = 1) : IsBoundedGenerator 𝓜 D normExponent i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .reindex_mul_scalar (.inr (by simpa using h.eq_zero_of_zsmul_eq_zero (fun _ _ => False) none none)) fun _ => .topPath
  · exact .one2
lemma IsBoundedGenerator.mono {i'} {f : (Λ → LatticeExpression l) → LaurentPoly} (e : i ≤ i') (h : IsBoundedGenerator 𝓜 D normExponent i Λ f) : IsBoundedGenerator 𝓜 D normExponent i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma IsBoundedGenerator.branchSelector (h : ContainsRelationProducts 𝓜 V) (hV : V.withinBounds D 0 i) (hm : 2 * 2 ^ l ≤ normExponent) (φ : @LocalRelation V) (r : @RelationInput V → Λ)
    (t : @RelationInput V → BinaryVector l) : IsBoundedGenerator 𝓜 D normExponent i Λ fun a => coordinatewiseRelationProduct V φ fun j p => a (r j) (p + t j) :=
  ⟨.inr (admissible_reindex_shift (h φ) (fun j => some (r j)) t),
    fun a => hasSizeBound.f670928 (relation_product_cube_input_size V φ) hV fun q => a (r q.1) (q.2 + t q.1),
    fun a => (hasSizeBound.norm_le_of_boundedBy (relation_product_cube_input_size V φ) hV fun q => a (r q.1) (q.2 + t q.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma card_lattice_expression_le : card (LatticeExpression l) ≤ 2 ^ 2 ^ l := by simp
end

abbrev boundedGeneratorFamily {𝓜 : BaseFamily l} {V : Val} (h : ContainsRelationProducts 𝓜 V) (D normExponent : ℕ) : GradedFunctionFamily where
  W := LatticeExpression l
  FieldInequalityAt := IsBoundedGenerator 𝓜 D normExponent
  reindex2 := IsBoundedGenerator.reindex2
  eq := IsBoundedGenerator.eq h
  constantLift := IsBoundedGenerator.constantLift h
  mono := IsBoundedGenerator.mono
  D := D
  normExponent := normExponent
  lw := 2 ^ l
  f670928 h := h.2.1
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
lemma card_auxiliary_generator_input_le (k : AuxiliaryGeneratorIndex H) : card (LinearGroup H G β ld k) ≤ 16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)) := by
  rcases k with ⟨x, y, w⟩ | ⟨q, s, v⟩
  · show card (Bool × Fin 4 ⊕ Fin (sideSharedArity x y)) ≤ _
    have : sideSharedArity x y ≤ 8 := by revert x y; decide
    simp; omega
  · show card (Bool × Fin β ⊕ (Bool × G) × Fin (translationEdgeArity (card H) β ld s)) ≤ _
    have : translationEdgeArity (card H) β ld s ≤ ld + 1 + 2 * β * card H := by cases s <;> simp [translationEdgeArity]
    have := Nat.mul_le_mul_left (2 * card G) this
    simp; omega

def combinedGeneratorSystem (V : Val) {J : Type} [Fintype J] (A : J → SideFactorFamily (LatticeExpression l)) (B : J → H → TranslationFactorFamily (LatticeExpression l) H G β ld) : BaseFamily l where
  squareCoords := @LocalRelation V ⊕ J × AuxiliaryGeneratorIndex H
  RelationInput := Sum.elim (fun _ => @RelationInput V) fun k => LinearGroup H G β ld k.2
  alpha_add_three_le_two_pow_I_two := fun | .inl _ => inferInstanceAs (Fintype (@RelationInput V)) | .inr k => inferInstanceAs (Fintype (LinearGroup H G β ld k.2))
  base := fun | .inl φ => coordinatewiseRelationProduct V φ | .inr k => auxiliaryGenerator (A k.1) (B k.1) k.2
end

theorem exists_combined_monomial_table {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ)
    {relationArity V : Val} {D i₀ s m : ℕ} {p : GadgetParams} (hD : 0 < D) (hle : relationArity.Le V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m → @hasSquareGadget V D j p l s ∧ @hasShiftGadget V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : BaseFamily l) (h : ContainsRelationProducts 𝓜 relationArity), card 𝓜.squareCoords ≤ card (@LocalRelation relationArity) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.RelationInput k) ≤ relationArity.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @hasCubeInputSize V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m → HasEqualityFactorization (boundedGeneratorFamily h D' (2 * s)) p j ∧ HasTranslationFactorizations (boundedGeneratorFamily h D' (2 * s)) p j fl β ld := by
  have hg' := fun j : Fin m => hg (i₀ + j) (Nat.le_add_right ..) (by omega)
  choose A a1 a2 using fun j => (hg' j).1
  choose B b1 b2 using fun j => (hg' j).2
  refine ⟨combinedGeneratorSystem relationArity A B, fun φ => base_admissible (combinedGeneratorSystem relationArity A B) (.inl φ), ?_, ?_, ?_, fun D' hD' j h1 h2 => ?_⟩
  · refine Fintype.card_sum.trans_le (Nat.add_le_add_left ?_ _)
    simp [TriState, sq, mul_comm, mul_assoc]
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin relationArity.a) ≤ _
      simp; omega
    · exact (card_auxiliary_generator_input_le k.2).trans (Nat.le_add_left ..)
  · rintro (φ | ⟨j, k | k⟩)
    exacts [@of_size_le V _ _ _ _ (hasSizeBound.lift' hle (relation_product_cube_input_size relationArity φ)) hs, (a2 j ..).1, (b2 j ..).1]
  · obtain ⟨j, rfl⟩ : ∃ j' : Fin m, j = i₀ + j' := ⟨⟨j - i₀, by omega⟩, by simp; omega⟩
    have key : ∀ k : AuxiliaryGeneratorIndex H, (∀ a, VarsInRange (i₀ + j) (i₀ + j + 1) (auxiliaryGenerator (A j) (B j) k a) ∧
        norm2 D (auxiliaryGenerator (A j) (B j) k a) ≤ 2 ^ (2 * s)) → IsBoundedGenerator (combinedGeneratorSystem relationArity A B) D' (2 * s) (i₀ + j + 1) _ (auxiliaryGenerator (A j) (B j) k) :=
      fun k h => ⟨.inr (base_admissible (combinedGeneratorSystem relationArity A B) (.inr (j, k))), fun a => (h a).1.mono zero_le le_rfl,
        fun a => (norm_antitone_denominator hD hD' _).trans (h a).2⟩
    exact ⟨⟨A j, (a1 j).imp fun ψ h => ⟨fun x => (h.1 x).lower_left_trace_eq_zero hD hD', h.2⟩,
        fun row st side => key (.inl (row, st, side)) (a2 j row st side).2⟩,
      fun q => ⟨B j q, fun x => (b1 j q x).lower_left_trace_eq_zero hD hD', fun st v => key (.inr (q, st, v)) (b2 j q st v).2⟩⟩

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
