/- Reading edition
Establishes plain size bounds for equal-halves indicators, local interpolation factors and
equality indicators, then bounds the size, variable range and norm of the combined stage
value, and shows tagged rows depend on single coordinates.
-/

module

public import P.Auxiliary.C.CombinedStageConsistencyRows

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s s' : ℕ} {J CodeBit T T' ι : Type} [Fintype J] [Fintype CodeBit] [Fintype T] [Fintype T']
  {A : FourVertexGadgets x w} {paddedTensor : SlotFactorFamily J CodeBit T x w} (intervalProjection2 : CodeBit ↪ T) (em : CombinedMaskIndex x ↪ Fin w)
  (e : (Option (MaskIndex x) ⊕ squareCoords x) ⊕ T ↪ T')

lemma auxiliary_space_block_equality (r : Bool × BlockCoordinate x w → ι) : hasSizeBound (x * w) fun z : ι → F => equalHalvesIndicator fun q => z (r q) :=
  (indicator_forall fun k => atom_relation (DependsOnOneCoord.coord3 (r (false, k))) (DependsOnOneCoord.coord3 (r (true, k))) (DependsOnOneCoord.coord3 (r (false, k)))
    fun a b _ => a = b).mono (by simp) fun _ => rfl

lemma auxiliary_space_row_factor (hA : ∀ b, hasSizeBound s (A b)) (c : Bool ⊕ CodeBit → ι) (u : periodMatrix3 x w → ι) (σ : TaggedSlotIndex x w → ι)
    (y : BlockCoordinate x w → ι) (t : Bool × BlockCoordinate x w → ι) :
    hasSizeBound (200 * (s + x * w + card (periodMatrix3 x w) + card (TaggedSlotIndex x w))) fun z : ι → F =>
      squareInterp A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k))
        fun k => z (t k) := by
  have h0 {Q : Type} [Fintype Q] (f : Q → ι) : hasSizeBound (card Q) fun z => indicator2 (∀ q, z (f q) = 0) :=
    (indicator_forall fun q => atom_relation (DependsOnOneCoord.coord3 (f q)) (DependsOnOneCoord.coord3 (f q)) (DependsOnOneCoord.coord3 (f q))
      fun a _ _ => a = 0).mono (by simp) fun _ => rfl
  have hB (b) : hasSizeBound s fun z => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) :=
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact DependsOnOneCoord.coord3 _)
  refine (circuit_ite (DependsOnOneCoord.coord3 (c (.inl true))) (circuit_ite (DependsOnOneCoord.coord3 (c (.inl false))) (hB false)
    ((hB true).mul (auxiliary_space_block_equality t))) (((h0 u).conj2 (h0 σ)).mul (auxiliary_space_block_equality t))).mono (by omega) fun z => ?_
  simp only [squareInterp, funext_iff, Pi.zero_apply]

lemma auxiliary_space_product_flags {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    hasSizeBound (card Q) fun z => indicator2 ((fun q => z (f q)) = g z) :=
  (indicator_forall (p := fun q z => z (f q) = g z q) fun q => (h q).elim
    (fun h => (atom_relation (DependsOnOneCoord.coord3 (f q)) (DependsOnOneCoord.coord3 (f q)) (DependsOnOneCoord.coord3 (f q)) fun a _ _ => a = 0).mono
      le_rfl fun z => by rw [h z])
    fun ⟨a, b, h⟩ => (atom_relation (DependsOnOneCoord.coord3 (f q)) (DependsOnOneCoord.coord3 a) (DependsOnOneCoord.coord3 b) fun p r t => p = r * t).mono
      le_rfl fun z => by rw [h z]).mono (by simp) fun _ => bool_indicator_congr funext_iff.symm

lemma auxiliary_space_combined_stage (hA : ∀ b, hasSizeBound s (A b)) (hL : ∀ κ, hasSizeBound s' (paddedTensor κ)) :
    hasSizeBound (card (Bool × TriBits J x) + (card (Bool × TriBits J x) +
      (card J * (200 * (s + x * w + card (periodMatrix3 x w) + card (TaggedSlotIndex x w))) + card (squareCoords x) * s')))
      (combinedStageValue A paddedTensor) := by
  refine congr_fun2 ((auxiliary_space_product_flags (fun q => .inr (.inr q)) ?_).mul
    ((auxiliary_space_product_flags (fun q => .inl (.inr (.inr q))) ?_).mul ((prod_uniform fun j => auxiliary_space_row_factor hA _ _ _ _ _).mul
      (prod_uniform fun κ => (hL κ.2).comp ?_)))) fun z => rfl
  all_goals first
    | rintro ⟨_, _ | _⟩ <;> first | exact .inl fun _ => rfl | exact .inr ⟨_, _, fun _ => rfl⟩
    | rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact DependsOnOneCoord.coord3 _

lemma combined_stage_range_and_norm (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ norm2 D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, VarsInRange (i + 1) (i + 1 + 1) (paddedTensor κ y) ∧ norm2 D (paddedTensor κ y) ≤ 2 ^ s')
    (z : CombinedInputIndex J CodeBit T x w → F) :
    VarsInRange i (i + 2) (combinedStageValue A paddedTensor z) ∧ norm2 D (combinedStageValue A paddedTensor z) ≤ 2 ^ (card J * (2 * s) + card (squareCoords x) * s') := by
  have e (p) (a : LaurentPoly) : norm2 D (indicator2 p * a) ≤ norm2 D a :=
    norm_mul_le2.trans (mul_le_of_le_one_left (normOf_nonneg ..) (norm_indicator_le_one p))
  unfold combinedStageValue taggedFactorProduct firstFlagIndicator
  constructor
  · refine (IsSign.indicator2 _).varsInRange.mul ((IsSign.indicator2 _).varsInRange.mul (VarsInRange.mul ?_ ?_))
    · exact (product_range_and_norm_bound hA _ _).1.mono le_rfl (by omega)
    · exact VarsInRange.abelianProd fun κ _ => (hL κ.2 _).1.mono (by omega) (by omega)
  · refine (e _ _).trans ((e _ _).trans (norm_mul_le2.trans ?_))
    rw [pow_add]
    refine mul_le_mul (product_range_and_norm_bound hA _ _).2 ?_ (normOf_nonneg ..) (by positivity)
    exact norm_prod_le_pow fun κ => (hL κ.2 _).2

lemma tagged_rows_depend_on_one_coord (q : ConsistencyRowIndex J x × ((Bool ⊕ T') ⊕ Fin w)) :
    DependsOnOneCoord fun z : CombinedInputIndex J CodeBit T x w → F => taggedConsistencyRows intervalProjection2 em e z q := by
  have : Nonempty (CombinedInputIndex J CodeBit T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine tagging_depends_on_one_coord e _ (fun p => ?_) q
  rcases p with ⟨⟨_ | _, _⟩ | _, ((_ | _) | _) | _⟩ <;>
    first | exact DependsOnOneCoord.coord3 _ | exact DependsOnOneCoord.dite2 (fun _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.const _

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
