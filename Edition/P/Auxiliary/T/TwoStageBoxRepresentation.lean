/- Reading edition
Defines two-stage auxiliary indices, weight flags, and taggedConsistencyRows, builds
two batchedBoxRep stages under gadget independence, sparsity, row-split, norm, and
local box hypotheses, and shows selectedCoordinate fixes true-slot rows and flags.
-/

module

public import P.Auxiliary.C.CoreDirectionalWeightBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev WeightFlagIndex (J : Type) (x : ℕ) := J ⊕ squareCoords x × J × Bool
abbrev FirstAuxIndex (J : Type) (x w : ℕ) := J × (MaskAssignmentIndex x w ⊕ TaggedSlotIndex x w) ⊕ Bool × WeightFlagIndex J x
abbrev SecondAuxIndex (J T : Type) (x w : ℕ) := squareCoords x × MaskPayloadIndex J T x w ⊕ Bool × WeightFlagIndex J x
abbrev CombinedInputIndex (J CodeBit T : Type) (x w : ℕ) := (BaseInputIndex J CodeBit x w ⊕ FirstAuxIndex J x w) ⊕ SecondAuxIndex J T x w
abbrev ConsistencyRowIndex (J : Type) (x : ℕ) := Option (MaskIndex x) × J ⊕ squareCoords x × J × TransferRowIndex (x + 1)
abbrev SelectedCoordIndex (J CodeBit : Type) (x : ℕ) :=
  (J × (Bool ⊕ CodeBit) ⊕ J × CombinedMaskIndex x) ⊕ squareCoords x × J × TransferRowIndex (x + 1) ⊕ Bool × WeightFlagIndex J x ⊕ Bool × WeightFlagIndex J x

variable {x w D i s u m : ℕ} {p : GadgetParams} {J CodeBit T T' : Type} [Fintype J] [Fintype CodeBit] [Fintype T] [Fintype T']
  (A : FourVertexGadgets x w) (paddedTensor : SlotFactorFamily J CodeBit T x w) (codeBitEmb : CodeBit ↪ T) (em : CombinedMaskIndex x ↪ Fin w) (e : (Option (MaskIndex x) ⊕ squareCoords x) ⊕ T ↪ T')

def firstWeightFlags (c : J → Bool ⊕ CodeBit → F) (m : J → CombinedMaskIndex x → F) (q : Bool × WeightFlagIndex J x) : F :=
  q.2.elim (fun j => m j (.inl (.inl q.1)) * c j (.inl false)) fun _ => 0
def secondWeightFlags (Y : squareCoords x → MaskPayloadIndex J T x w → F) (q : Bool × WeightFlagIndex J x) : F :=
  q.2.elim (fun _ => 0) fun r => Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl true)) *
    Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl false))
def firstFlagIndicator (z : BaseInputIndex J CodeBit x w → F) (a : FirstAuxIndex J x w → F) : LaurentPoly :=
  indicator2 ((fun q => a (.inr q)) = firstWeightFlags (fun j k => z (.inl (j, .inl k))) fun j k => a (.inl (j, .inl (.inl k))))
def firstStageValue (z : BaseInputIndex J CodeBit x w → F) (a : FirstAuxIndex J x w → F) : LaurentPoly :=
  firstFlagIndicator z a * pairedRowProduct A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (.inl (j, k))
def combinedStageValue (z : CombinedInputIndex J CodeBit T x w → F) : LaurentPoly :=
  indicator2 ((fun q => z (.inr (.inr q))) = secondWeightFlags fun κ k => z (.inr (.inl (κ, k)))) *
    (firstFlagIndicator (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
      taggedFactorProduct A paddedTensor (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) fun κ k => z (.inr (.inl (κ, k))))
def consistencyRows (z : CombinedInputIndex J CodeBit T x w → F) (q : ConsistencyRowIndex J x × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  q.1.elim (fun o => pairConsistencyInput codeBitEmb em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) o.1 (o.2, q.2)) fun κ => z (.inr (.inl (κ.1, κ.2, q.2)))
def taggedConsistencyRows (z : CombinedInputIndex J CodeBit T x w → F) : ConsistencyRowIndex J x × ((Bool ⊕ T') ⊕ Fin w) → F :=
  extendWithGroupTag e (Sum.map Prod.fst Prod.fst) (consistencyRows codeBitEmb em z)
def selectedCoordinate : SelectedCoordIndex J CodeBit x → CombinedInputIndex J CodeBit T x w :=
  Sum.elim (Sum.elim (fun q => .inl (.inl (.inl (q.1, .inl q.2)))) fun q => .inl (.inr (.inl (q.1, .inl (.inl q.2)))))
    (Sum.elim (fun q => .inr (.inl (q.1, q.2, .inl (.inl true))))
      (Sum.elim (fun q => .inl (.inr (.inr q))) fun q => .inr (.inr q)))

lemma tagged_pair_consistency_eq (z : CombinedInputIndex J CodeBit T x w → F) : pairConsistencyIndicator (taggedConsistencyRows codeBitEmb em e z) = pairConsistencyProduct codeBitEmb em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) fun κ k => z (.inr (.inl (κ, k))) := tagged_pair_consistency_sum_type e _

lemma wt_first_weight_flags (c : J → Bool ⊕ CodeBit → F) (m : J → CombinedMaskIndex x → F) (b : Bool) :
    wt (fun j => firstWeightFlags c m (b, j)) = wt fun j => m j (.inl (.inl b)) * c j (.inl false) := by
  rw [wt_sum_type]; exact congrArg (_ + ·) wt_zero
lemma wt_second_weight_flags (Y : squareCoords x → MaskPayloadIndex J T x w → F) (b : Bool) : wt (fun j => secondWeightFlags Y (b, j)) = ∑ κ, pairedFlagCount (Y κ) b := by
  have k : ∀ a b : F, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  rw [wt_sum_type, weight_prod_eq_sum_weights]
  simp only [secondWeightFlags, Sum.elim_inl, Sum.elim_inr, wt_zero, zero_add]
  simp only [wt, pairedFlagCount, k]

variable {A}
lemma first_stage_batched_box_rep (h0 : TrueBranchIndependent A) (h1 : HasSparseSupport A) (h2 : HasRowSplitGadget A D i p) :
    batchedBoxRep D i p (card J) 0 (fun z : BaseInputIndex J CodeBit x w → F => pairConsistencyIndicator (fun j => z (.inl j)) *
      indicator2 (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) (firstStageValue A) fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine batched_box_rep_add_weight_flags (f' := fun (z : BaseInputIndex J CodeBit x w → F) v => pairedRowProduct A (fun j k => z (.inl (j, .inl k)))
    (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) fun j k => v (j, k))
    (g := fun (z : BaseInputIndex J CodeBit x w → F) v => firstWeightFlags (fun j k => z (.inl (j, .inl k))) fun j k => v (j, .inl (.inl k)))
    (batched_box_rep_of_pointwise fun z => ?_)
  refine (paired_rows_batched_box_rep h0 h1 h2 (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    fun j q => z (.inr (q.1, j, q.2))).congr (fun _ => ?_) fun _ k => ?_
  · simp only [equalHalvesIndicator, prod_boolIndicator, Prod.forall (α := J)]; rfl
  · simp only [wt_first_weight_flags]
    exact sum_uncurry fun v : J → MaskAssignmentIndex x w ⊕ TaggedSlotIndex x w → F =>
      indicator2 ((fun b => wt fun j => v j (sideMaskIndex b) * z (.inl (j, .inl (.inl false)))) = k) * pairedRowProduct A _ _ _ v

lemma second_stage_batched_box_rep (h1 : HasSparseSupport A) (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ weightedCoeffNorm D (A b y) ≤ 2 ^ (2 * s))
    (h3 : HasLocalBoxRepresentations paddedTensor D (i + 1) p u m) :
    batchedBoxRep D (i + 1) p (card (squareCoords x) * u) (card J * (2 * s) + card (squareCoords x) * m)
      (fun z : (BaseInputIndex J CodeBit x w → F) × (FirstAuxIndex J x w → F) => firstStageValue A z.1 z.2)
      (fun z a => combinedStageValue A paddedTensor (Sum.elim (Sum.elim z.1 z.2) a) * pairConsistencyIndicator (taggedConsistencyRows codeBitEmb em e (Sum.elim (Sum.elim z.1 z.2) a)))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  simp only [combinedStageValue, tagged_pair_consistency_eq, mul_assoc]
  refine batched_box_rep_add_weight_flags (f' := fun (z : (BaseInputIndex J CodeBit x w → F) × (FirstAuxIndex J x w → F)) (Y : squareCoords x × MaskPayloadIndex J T x w → F) => firstFlagIndicator z.1 z.2 *
    (taggedFactorProduct A paddedTensor (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.1 (.inl (j, .inr k)))
      (fun j q => z.1 (.inr (q.1, j, q.2))) (fun j k => z.2 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inr k)))
      (fun κ k => Y (κ, k)) * pairConsistencyProduct codeBitEmb em (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inl k)))
      fun κ k => Y (κ, k))) (g := fun _ Y => secondWeightFlags fun κ k => Y (κ, k)) (batched_box_rep_of_pointwise fun z => ?_)
  refine ((batched_box_rep_mul_left (m' := 0) (labeled_tensor_batched_box_rep paddedTensor codeBitEmb em h1 hA h3 fun j k => z.2 (.inl (j, k))) (fun _ => firstFlagIndicator z.1 z.2)
    (fun _ => (IsSign.indicator2 _).varsInRange) fun _ => by simpa [firstFlagIndicator] using norm_indicator_le_one _).mono le_rfl (zero_add _).le).congr
    (fun _ => rfl) fun _ k => ?_
  simp only [wt_second_weight_flags]
  exact sum_uncurry fun Y : squareCoords x → MaskPayloadIndex J T x w → F => indicator2 ((fun b => ∑ κ, pairedFlagCount (Y κ) b) = k) *
    (firstFlagIndicator z.1 z.2 * (taggedFactorProduct A paddedTensor _ _ _ _ _ Y * pairConsistencyProduct codeBitEmb em _ _ Y))

lemma selected_eq_implies_rows_and_flags_eq (z z' : CombinedInputIndex J CodeBit T x w → F) (h : (fun q => z (selectedCoordinate q)) = fun q => z' (selectedCoordinate q)) :
    (∀ j, taggedConsistencyRows codeBitEmb em e z (j, .inl (.inl true)) = taggedConsistencyRows codeBitEmb em e z' (j, .inl (.inl true))) ∧
    ∀ c j, z (.inl (.inr (.inr (c, j)))) = z' (.inl (.inr (.inr (c, j)))) ∧
      z (.inr (.inr (c, j))) = z' (.inr (.inr (c, j))) := by
  have h := congrFun h
  refine ⟨?_, fun c j => ⟨h (.inr (.inr (.inl (c, j)))), h (.inr (.inr (.inr (c, j))))⟩⟩
  rintro (⟨_ | r, j⟩ | q)
  exacts [h (.inl (.inl (j, .inl true))), h (.inl (.inr (j, .inl r))), h (.inr (.inl q))]

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
