/- Reading edition
Pads box coordinates through an embedding into a fixed layered layout and transfers the
representation, flag-count, fixed-flag and cut-weight results to the padded tensor for
key-invariant input data.
-/

module

public import P.Auxiliary.M.MatchingSnapshotSizeBounds
public import P.Auxiliary.C.CutWeightBoundForMaskedTensor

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
def padBoxes (y : I × ((Bool ⊕ T) ⊕ U) → F) : I' × ((Bool ⊕ T') ⊕ U) → F :=
  Function.extend (boxEmbedding rowEquiv eT) y 0
lemma padBoxes_apply_embedding (y : I × ((Bool ⊕ T) ⊕ U) → F) (p) : padBoxes rowEquiv eT y (boxEmbedding rowEquiv eT p) = y p := by
  exact (boxEmbedding rowEquiv eT).injective.extend_apply y 0 p
lemma padBoxes_bool (y : I × ((Bool ⊕ T) ⊕ U) → F) (i b) :
    padBoxes rowEquiv eT y (rowEquiv i, .inl (.inl b)) = y (i, .inl (.inl b)) := by
  exact padBoxes_apply_embedding rowEquiv eT y (i, .inl (.inl b))
lemma padBoxes_payload (y : I × ((Bool ⊕ T) ⊕ U) → F) (i u) :
    padBoxes rowEquiv eT y (rowEquiv i, .inr u) = y (i, .inr u) := by
  exact padBoxes_apply_embedding rowEquiv eT y (i, .inr u)
lemma padBoxes_tag (y : I × ((Bool ⊕ T) ⊕ U) → F) (i t) :
    padBoxes rowEquiv eT y (rowEquiv i, .inl (.inr t)) =
      Function.extend eT (fun t => y (i, .inl (.inr t))) 0 t := by
  by_cases ht : ∃ a, eT a = t
  · obtain ⟨a, rfl⟩ := ht
    exact (padBoxes_apply_embedding rowEquiv eT y (i, .inl (.inr a))).trans
      (eT.injective.extend_apply (fun t => y (i, .inl (.inr t))) 0 a).symm
  rw [padBoxes, Function.extend_apply', Function.extend_apply' _ _ _ ht]
  · rfl
  rintro ⟨⟨i', (b | a) | u⟩, h⟩ <;> simp_all [boxEmbedding]
lemma pairConsistencyIndicator_padBoxes (y : I × ((Bool ⊕ T) ⊕ U) → F) : pairConsistencyIndicator (padBoxes rowEquiv eT y) = pairConsistencyIndicator y := by
  rw [pairing_indicator_eq, pairing_indicator_eq]
  refine bool_indicator_congr ?_
  simp only [TaggedPairing, rowEquiv.surjective.forall, rowEquiv.surjective.exists, padBoxes_bool, padBoxes_payload, padBoxes_tag,
    rowEquiv.injective.eq_iff, (Function.extend_injective eT.injective 0).eq_iff]
lemma eq_padBoxes_of_zero_off_range {y : I' × ((Bool ⊕ T') ⊕ U) → F}
    (h : ∀ p, (¬ ∃ a, boxEmbedding rowEquiv eT a = p) → y p = 0) :
    y = padBoxes rowEquiv eT fun p => y (boxEmbedding rowEquiv eT p) := by
  funext p
  by_cases hp : ∃ a, boxEmbedding rowEquiv eT a = p
  · obtain ⟨a, rfl⟩ := hp
    rw [padBoxes_apply_embedding]
  rw [h p hp, padBoxes, Function.extend_apply' _ _ _ hp]
  rfl
end

variable {J CodeBit R L S T : Type} [Fintype J] [Fintype CodeBit] [Fintype R] [Fintype L] [Fintype S]
  [Fintype T]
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

def LayeredLayout.rowEquiv (J : Type) : J × BoxRow (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S) :=
  (Equiv.refl J).prodCongr E.e₆
def LayeredLayout.normalize_with_positions (c : J × (Bool ⊕ CodeBit) → F) (z : J × L → F)
    (y : (J × BoxRow (Bool ⊕ R)) × BoxColumn (Bool ⊕ R) (t + 1) w → F) : LaurentPoly :=
  combinedTensor E.e₁ E.e₂ E.e₃ A (permutationTags g M E.e₄ E.e₅ c (unmatchedRankBits g M c n))
    (fun p => routedValue g M c (fun y => z (y, p.2.2)) p.2.1 p.1) y
def LayeredLayout.paddedTensor (z : (J × (Bool ⊕ CodeBit) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) :
    LaurentPoly :=
  indicator2 (∀ p, (¬ ∃ a, boxEmbedding (E.rowEquiv J) E.e₇ a = p) → z (.inr p) = 0) *
    E.normalize_with_positions g M A (fun p => z (.inl (.inl p))) (fun p => z (.inl (.inr p)))
      fun p => z (.inr (boxEmbedding (E.rowEquiv J) E.e₇ p))

variable {A}
lemma paddedTensor_size_bound (hA : ∀ b, hasSizeBound s (A b)) (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) :
    hasSizeBound (card J * (card (((Bool × Bool) ⊕ S) × ((Bool ⊕ T) ⊕ Fin w)) +
      50 * 2 ^ matchingDependencyBound M * (n + card (BoxInputIndex (t + 1) L) + 1) +
      1000 * (s + card (BoxRow (Bool ⊕ R) × BoxColumn (Bool ⊕ R) (t + 1) w) + card (BoxAuxIndex (Bool ⊕ R) k w L) +
        1)))
      (E.paddedTensor g M A) := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact congr_fun2 representable_one fun z => by simp [LayeredLayout.paddedTensor, LayeredLayout.normalize_with_positions, combinedTensor, indicator2]
  exact (size_bound_subst_routed_box_input g M E.e₄ E.e₅ (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) hn ((indicator_forall fun q =>
    atom_relation (.coord3 (Sum.inl (Sum.inr q))) (.const 0) (.const 0) fun a _ _ =>
      (¬ ∃ a', boxEmbedding (E.rowEquiv J) E.e₇ a' = q) → a = 0).mul (prod_uniform fun j =>
    (boxTensor_size_bound E.e₁ E.e₂ E.e₃ A hA ((Fintype.equivFin J j).isLt.trans_le hk)).comp
      (g := fun x =>
      Sum.elim (fun q => x (Sum.inr (j, q)))
        fun q => x (Sum.inl (Sum.inr (boxEmbedding (E.rowEquiv J) E.e₇ ((j, q.1), q.2)))))
      fun i => by cases i <;> exact .coord3 _))).mono
    (le_of_eq (by simp only [Fintype.card_prod]; ring)) fun x => rfl

lemma paddedTensor_bounds (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ norm2 D (A b y) ≤ 2 ^ (2 * s)) (z) :
    VarsInRange i (i + 1) (E.paddedTensor g M A z) ∧
      norm2 D (E.paddedTensor g M A z) ≤ 2 ^ (card J * (card (BoxAuxIndex (Bool ⊕ R) k w L) + 4 * s)) := by
  refine ⟨(IsSign.indicator2 _).varsInRange.mul (VarsInRange.abelianProd fun j _ => (boxTensor_bounds E.e₁ E.e₂ E.e₃ A hA _ _).1),
    norm_indicator_mul_le.trans ?_⟩
  exact norm_prod_le_pow fun j => (boxTensor_bounds E.e₁ E.e₂ E.e₃ A hA _ _).2

lemma weighted_sum_paddedTensor (c z) (G : ((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → LaurentPoly) :
    ∑ y, G y * (E.paddedTensor g M A (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y) =
      ∑ y, G (padBoxes (E.rowEquiv J) E.e₇ y) * (E.normalize_with_positions g M A c z y * pairConsistencyIndicator y) := by
  simp only [LayeredLayout.paddedTensor, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm (G _)]
  rw [sum_indicator_support_eq_extend]
  simp only [← padBoxes.eq_1, padBoxes_apply_embedding, pairConsistencyIndicator_padBoxes]

lemma exists_unpadded_of_nonzero {c z y} (h : E.paddedTensor g M A (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y ≠ 0) :
    ∃ y₀, y = padBoxes (E.rowEquiv J) E.e₇ y₀ ∧ E.normalize_with_positions g M A c z y₀ * pairConsistencyIndicator y₀ ≠ 0 := by
  simp only [LayeredLayout.paddedTensor, Sum.elim_inl, Sum.elim_inr, mul_assoc] at h
  have hy := eq_padBoxes_of_zero_off_range (E.rowEquiv J) E.e₇ (of_indicator_ne_zero (left_ne_zero_of_mul h))
  refine ⟨_, hy, ?_⟩
  rw [← pairConsistencyIndicator_padBoxes (E.rowEquiv J) E.e₇, ← hy]
  exact right_ne_zero_of_mul h

lemma padBoxes_flag (y : (J × BoxRow (Bool ⊕ R)) × BoxColumn (Bool ⊕ R) (t + 1) w → F) (j s b r) :
    padBoxes (E.rowEquiv J) E.e₇ y ((j, .inl (s, b)), .inl (.inl r)) =
      y ((j, .inr (s, some (.inl b))), .inl (.inl r)) := by
  rw [← E.flag s b]
  exact padBoxes_bool (E.rowEquiv J) E.e₇ y (j, .inr (s, some (.inl b))) r

def paddedFlagCount (y : (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, b)), .inl (.inl true)) = 1 ∧
    y ((p.1, .inl (p.2, b)), .inl (.inl false)) = 1}
lemma paddedFlagCount_padBoxes (y : (J × BoxRow (Bool ⊕ R)) × BoxColumn (Bool ⊕ R) (t + 1) w → F) :
    paddedFlagCount (padBoxes (E.rowEquiv J) E.e₇ y) = left_independent_input_proof y := by
  funext b
  simp only [paddedFlagCount, left_independent_input_proof, padBoxes_flag]

variable (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) (h : LocalExpansionData D i p γ A) {c : J × (Bool ⊕ CodeBit) → F}
  {μ : J → J}
  (hμ : OppositeKeyPairing c μ)
include hk hn h hμ

theorem active_key_equality_expansion : batchedBoxRep D i p (2 * card J) (card J * card L)
    (fun z : J × L → F =>
      indicator2 (∀ a b, sameActiveKey (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => E.paddedTensor g M A (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y) fun _ y => paddedFlagCount y := by
  obtain ⟨π, hc, hPiSpec⟩ := hμ.exists_encoded_permutation_iff_consistent (g := g) (D := M) E.e₄ E.e₅ hn
  refine (precomp2 (permutation_equality_expansion E.e₁ E.e₂ E.e₃ hk h hc)
    fun z q => routedValue g M c (fun y => z (y, q.2.2)) q.2.1 q.1).congr (fun z => bool_indicator_congr
      ⟨fun H y l => (hPiSpec _).1 (fun a b m => H a b m l) y,
        fun H a b m l => (hPiSpec _).2 (fun y => H y l) a b m⟩)
    fun z k => (weighted_sum_paddedTensor E g M c z _).trans ?_
  simp only [paddedFlagCount_padBoxes, LayeredLayout.normalize_with_positions]

theorem padded_flag_weight_le_twice_count (z y) (H : E.paddedTensor g M A (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * paddedFlagCount y b := by
  obtain ⟨π, hc, -⟩ := hμ.exists_encoded_permutation_iff_consistent (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨y₀, rfl, H₀⟩ := exists_unpadded_of_nonzero E g M H
  rw [paddedFlagCount_padBoxes]
  simp only [padBoxes_flag]
  exact flag_weight_le_twice_count E.e₁ E.e₂ E.e₃ hk h.mask hc H₀ b

theorem exists_fixed_padded_orientation : ∃ ρ : J × Bool × Bool → F, ∀ z y,
    E.paddedTensor g M A (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r := by
  obtain ⟨π, hc, -⟩ := hμ.exists_encoded_permutation_iff_consistent (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨ρ, hρ⟩ := exists_fixed_orientation_on_support E.e₁ E.e₂ E.e₃ hk h.mask hc
  refine ⟨fun r => ρ r.1 r.2.1, fun z y H r => ?_⟩
  obtain ⟨y₀, rfl, H₀⟩ := exists_unpadded_of_nonzero E g M H
  obtain ⟨j, s, b⟩ := r
  rw [padBoxes_flag]
  exact hρ _ _ H₀ _ _ _

theorem restricted_paddedTensor_cut_bound (hGammaNonneg11 : 0 ≤ γ) (α : J × ((Bool × Bool) ⊕ S) → F) :
    CutOutInWeight2 (fun r : J × L => decide (c (r.1, .inl false) = 1))
      (wt (permutationTags g M E.e₄ E.e₅ c (unmatchedRankBits g M c n) · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, indicator2 (∀ j, y (j, .inl (.inl true)) = α j) *
        (E.paddedTensor g M A (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y) := by
  obtain ⟨π, hc, -⟩ := hμ.exists_encoded_permutation_iff_consistent (g := g) (D := M) E.e₄ E.e₅ hn
  have e1 : wt (α ∘ E.rowEquiv J) = wt α := Finset.card_equiv (E.rowEquiv J) (by simp)
  refine (((restricted_tensor_cut_bound E.e₁ E.e₂ E.e₃ hk hGammaNonneg11 h hc (α ∘ E.rowEquiv J)).sub2
    (fun z q => routedValue g M c (fun y => z (y, q.2.2)) q.2.1 q.1) ?_).congr
    fun z => (weighted_sum_paddedTensor E g M c z _).trans ?_).mono (by rw [e1]; simp [LayeredLayout.rowEquiv, E.flag])
  · rintro ⟨j, _ | _, l⟩ x y H
    · simp only [routedValue_false]; split_ifs with hs; exacts [H _ (by simp [(selectedSource_has_false_role hs).2]), rfl]
    simp only [routedValue_true]; split_ifs with ht
    exacts [H _ (by simp [ht.2.2 rfl, (permutationTags_active_iff E.e₄ E.e₅ _ j).2 (.inl ht)]), rfl]
  simp only [(E.rowEquiv J).surjective.forall, padBoxes_bool, Function.comp_apply, LayeredLayout.normalize_with_positions]

end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
