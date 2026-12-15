/- Reading edition
Extends tensor coordinates by zero, proves that padding preserves pair consistency, and
transfers expansion, flag, and cut weight bounds to the active key equality construction.
-/

module

public import P.Auxiliary.M.MatchingAndRoutingGraphSizeBounds
public import P.Auxiliary.C.CutWeightBoundsForPermutationTensors

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.HeightTransfer2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

section
variable {I I' T T' U : Type} (rowEquiv : I ≃ I') (eT : T ↪ T')
def boxEmbedding : I × ((Bool ⊕ T) ⊕ U) ↪ I' × ((Bool ⊕ T') ⊕ U) :=
  rowEquiv.toEmbedding.prodMap (((Function.Embedding.refl Bool).sumMap eT).sumMap (.refl U))
def padBoxes (y : I × ((Bool ⊕ T) ⊕ U) → F) : I' × ((Bool ⊕ T') ⊕ U) → F := Function.extend (boxEmbedding rowEquiv eT) y 0
lemma padBoxes_apply_embedding (y : I × ((Bool ⊕ T) ⊕ U) → F) (p) : padBoxes rowEquiv eT y (boxEmbedding rowEquiv eT p) = y p :=
  (boxEmbedding rowEquiv eT).injective.extend_apply ..
lemma padBoxes_bool (y : I × ((Bool ⊕ T) ⊕ U) → F) (i b) : padBoxes rowEquiv eT y (rowEquiv i, .inl (.inl b)) = y (i, .inl (.inl b)) :=
  padBoxes_apply_embedding rowEquiv eT y (i, .inl (.inl b))
lemma padBoxes_payload (y : I × ((Bool ⊕ T) ⊕ U) → F) (i u) : padBoxes rowEquiv eT y (rowEquiv i, .inr u) = y (i, .inr u) :=
  padBoxes_apply_embedding rowEquiv eT y (i, .inr u)
lemma padBoxes_tag (y : I × ((Bool ⊕ T) ⊕ U) → F) (i t) :
    padBoxes rowEquiv eT y (rowEquiv i, .inl (.inr t)) = Function.extend eT (fun t => y (i, .inl (.inr t))) 0 t := by
  by_cases q : ∃ s, eT s = t
  · obtain ⟨s, rfl⟩ := q
    exact (padBoxes_apply_embedding rowEquiv eT y (i, .inl (.inr s))).trans
      (eT.injective.extend_apply (fun t => y (i, .inl (.inr t))) 0 s).symm
  · rw [Function.extend_apply' _ _ _ q, padBoxes, Function.extend_apply']; · rfl
    rintro ⟨⟨_, (_ | s) | _⟩, h⟩ <;> simp [boxEmbedding] at h
    exact q ⟨s, h.2⟩
lemma pairConsistencyIndicator_padBoxes (y : I × ((Bool ⊕ T) ⊕ U) → F) : pairConsistencyIndicator (padBoxes rowEquiv eT y) = pairConsistencyIndicator y := by
  rw [pairing_indicator_eq, pairing_indicator_eq]
  simp only [TaggedPairing, rowEquiv.surjective.forall, rowEquiv.surjective.exists, padBoxes_bool, padBoxes_payload, padBoxes_tag, funext_iff, extend_zero_eq_iff,
    rowEquiv.injective.eq_iff]
lemma eq_padBoxes_of_zero_off_range {y : I' × ((Bool ⊕ T') ⊕ U) → F} (h : ∀ p, (¬ ∃ a, boxEmbedding rowEquiv eT a = p) → y p = 0) :
    y = padBoxes rowEquiv eT fun p => y (boxEmbedding rowEquiv eT p) := funext fun p => by
  by_cases q : ∃ a, boxEmbedding rowEquiv eT a = p
  · obtain ⟨a, rfl⟩ := q; rw [padBoxes_apply_embedding]
  · rw [h p q, padBoxes, Function.extend_apply' _ _ _ q]; rfl
end

variable {J CodeBit R L S T : Type} [Fintype J] [Fintype CodeBit] [Fintype R] [Fintype L] [Fintype S] [Fintype T]
  {k t n w s D i : ℕ} {p : GadgetParams} {γ : ℝ}

structure LayeredLayout (CodeBit R S T : Type) (k t n w : ℕ) where
  e₁ : Bool × Fin k ↪ Fin (t + 1)
  e₂ : Fin 3 × Fin k ↪ Fin w
  e₃ : Bool ⊕ R ↪ Fin w
  e₄ : CodeBit ↪ Fin t
  e₅ : Fin n ↪ Fin t
  e₆ : BoxRow (Bool ⊕ R) ≃ (Bool × Bool) ⊕ S
  e₇ : BoxTagIndex (Bool ⊕ R) (t + 1) ↪ T
  flag : ∀ s b, e₆ (.inr (s, some (.inl b))) = .inl (s, b)

variable (E : LayeredLayout CodeBit R S T k t n w) (g : ℕ → Equiv.Perm J) (M : ℕ)
  (A : Bool → (MaskPayloadIndex (Bool ⊕ R) w ⊕ Bool × L → F) → LaurentPoly)

def LayeredLayout.rowEquiv (J : Type) : J × BoxRow (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S) := (Equiv.refl J).prodCongr E.e₆
def LayeredLayout.normalize_with_positions (c : J × (Bool ⊕ CodeBit) → F) (z : J × L → F) (y : (J × BoxRow (Bool ⊕ R)) × BoxColumn (Bool ⊕ R) (t + 1) w → F) : LaurentPoly :=
  combinedTensor E.e₁ E.e₂ E.e₃ A (permutationTags g M E.e₄ E.e₅ c (unmatchedRankBits g M c n)) (fun p => routedValue g M c (fun y => z (y, p.2.2)) p.2.1 p.1) y
def LayeredLayout.paddedTensor (z : (J × (Bool ⊕ CodeBit) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) : LaurentPoly :=
  indicator2 (∀ p, (¬ ∃ a, boxEmbedding (E.rowEquiv J) E.e₇ a = p) → z (.inr p) = 0) *
    E.normalize_with_positions g M A (fun p => z (.inl (.inl p))) (fun p => z (.inl (.inr p))) fun p => z (.inr (boxEmbedding (E.rowEquiv J) E.e₇ p))

variable {A}
lemma paddedTensor_size_bound (hA : ∀ b, hasSizeBound s (A b)) (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) :
    hasSizeBound (card J * (card (((Bool × Bool) ⊕ S) × ((Bool ⊕ T) ⊕ Fin w)) + 50 * 2 ^ matchingDependencyBound M * (n + card (BoxInputIndex (t + 1) L) + 1) +
      1000 * (s + card (BoxRow (Bool ⊕ R) × BoxColumn (Bool ⊕ R) (t + 1) w) + card (BoxAuxIndex (Bool ⊕ R) k w L) + 1)))
      (E.paddedTensor g M A) := by
  rcases isEmpty_or_nonempty J with hIndexJ | hIndexJ
  · exact congr_fun2 representable_one fun z => by simp [LayeredLayout.paddedTensor, LayeredLayout.normalize_with_positions, combinedTensor]
  let ι := (J × (Bool ⊕ CodeBit) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w)
  have nodes := prod_uniform fun j : J => reindex_vars (κ := ι ⊕ J × BoxInputIndex (t + 1) L)
    (boxTensor_size_bound E.e₁ E.e₂ E.e₃ A hA ((Fintype.equivFin J j).2.trans_le hk))
    (Sum.elim (fun i => .inr (j, i)) fun p => .inl (.inr (boxEmbedding (E.rowEquiv J) E.e₇ ((j, p.1), p.2))))
  have layerGateVars := size_bound_subst_routed_box_input g M E.e₄ E.e₅ (ι := ι) (fun p => .inl (.inl p)) (fun p => .inl (.inr p)) hn nodes
  have zero := indicator_forall fun p => atom_relation (ι := ι) (.coord3 (.inr p)) (.coord3 (.inr p)) (.coord3 (.inr p)) fun a _ _ =>
    (¬ ∃ a, boxEmbedding (E.rowEquiv J) E.e₇ a = p) → a = 0
  refine of_size_le (congr_fun2 (zero.mul layerGateVars) fun z => congrArg (_ * ·) (prod_congr rfl fun j _ => congrArg _ ?_))
    (le_of_eq ?_)
  · ext ((i | i) | i) <;> rfl
  · simp only [Fintype.card_prod J, Fintype.card_prod (J × _), Fintype.card_prod (_ ⊕ S)]; ring

lemma paddedTensor_bounds (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ norm2 D (A b y) ≤ 2 ^ (2 * s)) (z) :
    VarsInRange i (i + 1) (E.paddedTensor g M A z) ∧ norm2 D (E.paddedTensor g M A z) ≤ 2 ^ (card J * (card (BoxAuxIndex (Bool ⊕ R) k w L) + 4 * s)) :=
  ⟨(IsSign.indicator2 _).f670928.mul (.abelianProd fun _ _ => (boxTensor_bounds _ _ _ A hA ..).1),
    norm_indicator_mul_le.trans (norm_prod_le_pow fun _ => (boxTensor_bounds _ _ _ A hA ..).2)⟩

lemma weighted_sum_paddedTensor (c z) (G : ((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → LaurentPoly) :
    ∑ y, G y * (E.paddedTensor g M A (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y) =
      ∑ y, G (padBoxes (E.rowEquiv J) E.e₇ y) * (E.normalize_with_positions g M A c z y * pairConsistencyIndicator y) := by
  simp only [LayeredLayout.paddedTensor, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm (G _) (indicator2 _), sum_indicator_support_eq_extend]
  exact sum_congr rfl fun y _ => by
    change G (padBoxes _ _ y) * (E.normalize_with_positions g M A c z (fun p => padBoxes _ _ y _) * pairConsistencyIndicator (padBoxes _ _ y)) = _
    simp only [padBoxes_apply_embedding, pairConsistencyIndicator_padBoxes]

lemma exists_unpadded_of_nonzero {c z y} (h : E.paddedTensor g M A (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y ≠ 0) :
    ∃ y₀, y = padBoxes (E.rowEquiv J) E.e₇ y₀ ∧ E.normalize_with_positions g M A c z y₀ * pairConsistencyIndicator y₀ ≠ 0 := by
  rw [LayeredLayout.paddedTensor, mul_assoc] at h
  have e := eq_padBoxes_of_zero_off_range (y := y) _ _ (of_indicator_ne_zero (left_ne_zero_of_mul h))
  refine ⟨_, e, ?_⟩
  rw [← pairConsistencyIndicator_padBoxes (E.rowEquiv J) E.e₇, ← e]
  exact right_ne_zero_of_mul h

lemma padBoxes_flag (y : (J × BoxRow (Bool ⊕ R)) × BoxColumn (Bool ⊕ R) (t + 1) w → F) (j s b r) :
    padBoxes (E.rowEquiv J) E.e₇ y ((j, .inl (s, b)), .inl (.inl r)) = y ((j, .inr (s, some (.inl b))), .inl (.inl r)) := by
  rw [← E.flag]; exact padBoxes_bool (E.rowEquiv J) E.e₇ y (j, _) r

def paddedFlagCount (y : (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, b)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, b)), .inl (.inl false)) = 1}
lemma paddedFlagCount_padBoxes (y : (J × BoxRow (Bool ⊕ R)) × BoxColumn (Bool ⊕ R) (t + 1) w → F) : paddedFlagCount (padBoxes (E.rowEquiv J) E.e₇ y) = left_independent_input_proof y := by
  funext b; simp only [paddedFlagCount, left_independent_input_proof, padBoxes_flag]

variable (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) (h : LocalExpansionData D i p γ A) {c : J × (Bool ⊕ CodeBit) → F} {μ : J → J}
  (hμ : OppositeKeyPairing c μ)
include hk hn h hμ

theorem active_key_equality_expansion : batchedBoxRep D i p (2 * card J) (card J * card L)
    (fun z : J × L → F => indicator2 (∀ a b, sameActiveKey (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => E.paddedTensor g M A (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y) fun _ y => paddedFlagCount y := by
  obtain ⟨π, h1, h2⟩ := hμ.exists_encoded_permutation_iff_consistent (g := g) (D := M) E.e₄ E.e₅ hn
  refine (precomp2 (permutation_equality_expansion E.e₁ E.e₂ E.e₃ hk h h1) fun (z : J × L → F) p =>
    routedValue g M c (fun y => z (y, p.2.2)) p.2.1 p.1).congr (fun z => bool_indicator_congr ?_) fun z m => ?_
  · exact ⟨fun H y k => (h2 fun y => z (y, k)).1 (fun a b m => H a b m k) y,
      fun H a b m k => (h2 fun y => z (y, k)).2 (fun y => H y k) a b m⟩
  · simp only [weighted_sum_paddedTensor, paddedFlagCount_padBoxes, LayeredLayout.normalize_with_positions]

theorem padded_flag_weight_le_twice_count (z y) (H : E.paddedTensor g M A (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * paddedFlagCount y b := by
  obtain ⟨π, h1, -⟩ := hμ.exists_encoded_permutation_iff_consistent (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨y, rfl, H'⟩ := exists_unpadded_of_nonzero E g M H
  simp only [paddedFlagCount_padBoxes, padBoxes_flag]
  exact flag_weight_le_twice_count E.e₁ E.e₂ E.e₃ hk h.mask h1 H' b

theorem exists_fixed_padded_orientation : ∃ ρ : J × Bool × Bool → F, ∀ z y, E.paddedTensor g M A (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r := by
  obtain ⟨π, h1, -⟩ := hμ.exists_encoded_permutation_iff_consistent (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨ρ, hρ⟩ := exists_fixed_orientation_on_support E.e₁ E.e₂ E.e₃ hk h.mask h1
  refine ⟨fun r => ρ r.1 r.2.1, fun z y H r => ?_⟩
  obtain ⟨y, rfl, H'⟩ := exists_unpadded_of_nonzero E g M H
  exact (padBoxes_flag E y r.1 r.2.1 r.2.2 _).trans (hρ _ _ H' ..)

theorem restricted_paddedTensor_cut_bound (hGammaNe : 0 ≤ γ) (α : J × ((Bool × Bool) ⊕ S) → F) :
    CutOutInWeight2 (fun r : J × L => decide (c (r.1, .inl false) = 1))
      (wt (permutationTags g M E.e₄ E.e₅ c (unmatchedRankBits g M c n) · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, indicator2 (∀ j, y (j, .inl (.inl true)) = α j) * (E.paddedTensor g M A (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y) := by
  obtain ⟨π, h1, -⟩ := hμ.exists_encoded_permutation_iff_consistent (g := g) (D := M) E.e₄ E.e₅ hn
  refine (((restricted_tensor_cut_bound E.e₁ E.e₂ E.e₃ hk hGammaNe h h1 fun j => α (E.rowEquiv J j)).sub2 (fun (z : J × L → F) p =>
    routedValue g M c (fun y => z (y, p.2.2)) p.2.1 p.1) ?_).mono (le_of_eq ?_)).congr fun z => ?_
  · rintro ⟨y, _ | _, i⟩ x x' e
    · simp only [routedValue_false]
      split_ifs with t
      exacts [e _ (by simp [(selectedSource_has_false_role t).2]), rfl]
    · simp only [routedValue_true]
      split_ifs with t
      exacts [e _ (by simp [t.2, permutationTags_active_iff, t]), rfl]
  · have e1 : wt (fun j => α (E.rowEquiv J j)) = wt α := card_equiv (E.rowEquiv J) (by simp)
    rw [e1]
    simp [LayeredLayout.rowEquiv, E.flag]
  · simp only [weighted_sum_paddedTensor, (E.rowEquiv J).surjective.forall, padBoxes_bool, LayeredLayout.normalize_with_positions]

end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
