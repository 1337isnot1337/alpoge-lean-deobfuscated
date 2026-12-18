/- Reading edition
Assembles first-stage and combined-stage values with flag indicators and consistency rows,
computes weights of flag selections, and proves batched box representations relating stage
values to pair-consistency indicators.
-/

module
public import P.Auxiliary.P.PairedCoreWeightBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev TriBits (J : Type) (x : ℕ) := J ⊕ squareCoords x × J × Bool
abbrev FirstAuxIndex (J : Type) (x w : ℕ) := J × (periodMatrix3 x w ⊕ TaggedSlotIndex x w) ⊕ Bool × TriBits J x
abbrev SecondAuxIndex (J T : Type) (x w : ℕ) := squareCoords x × MaskPayloadIndex J T x w ⊕ Bool × TriBits J x
abbrev CombinedInputIndex (J CodeBit T : Type) (x w : ℕ) := (BaseInputIndex J CodeBit x w ⊕ FirstAuxIndex J x w) ⊕ SecondAuxIndex J T x w
abbrev ConsistencyRowIndex (J : Type) (x : ℕ) := Option (MaskIndex x) × J ⊕ squareCoords x × J × TransferRowIndex (x + 1)
abbrev IsPlaneNorm (J CodeBit : Type) (x : ℕ) :=
  (J × (Bool ⊕ CodeBit) ⊕ J × CombinedMaskIndex x) ⊕ squareCoords x × J × TransferRowIndex (x + 1) ⊕ Bool × TriBits J x ⊕ Bool × TriBits J x

variable {x w D i s u m : ℕ} {p : GadgetParams} {J CodeBit T T' : Type} [Fintype J] [Fintype CodeBit] [Fintype T] [Fintype T']
  (A : FourVertexGadgets x w) (paddedTensor : SlotFactorFamily J CodeBit T x w) (intervalProjection2 : CodeBit ↪ T) (em : CombinedMaskIndex x ↪ Fin w) (e : (Option (MaskIndex x) ⊕ squareCoords x) ⊕ T ↪ T')

def firstWeightFlags (c : J → Bool ⊕ CodeBit → F) (m : J → CombinedMaskIndex x → F) (q : Bool × TriBits J x) : F :=
  q.2.elim (fun j => m j (.inl (.inl q.1)) * c j (.inl false)) fun _ => 0
def secondWeightFlags (Y : squareCoords x → MaskPayloadIndex J T x w → F) (q : Bool × TriBits J x) : F :=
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
  q.1.elim (fun o => pairConsistencyInput intervalProjection2 em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) o.1 (o.2, q.2)) fun κ => z (.inr (.inl (κ.1, κ.2, q.2)))
def taggedConsistencyRows (z : CombinedInputIndex J CodeBit T x w → F) : ConsistencyRowIndex J x × ((Bool ⊕ T') ⊕ Fin w) → F :=
  extend5 e (Sum.map Prod.fst Prod.fst) (consistencyRows intervalProjection2 em z)
def selectedCoordinate : IsPlaneNorm J CodeBit x → CombinedInputIndex J CodeBit T x w :=
  Sum.elim (Sum.elim (fun q => .inl (.inl (.inl (q.1, .inl q.2)))) fun q => .inl (.inr (.inl (q.1, .inl (.inl q.2)))))
    (Sum.elim (fun q => .inr (.inl (q.1, q.2, .inl (.inl true))))
      (Sum.elim (fun q => .inl (.inr (.inr q))) fun q => .inr (.inr q)))

lemma tagged_pair_consistency_eq (z : CombinedInputIndex J CodeBit T x w → F) : pairConsistencyIndicator (taggedConsistencyRows intervalProjection2 em e z) = SupportedOnSelector intervalProjection2 em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) fun κ k => z (.inr (.inl (κ, k))) :=
  tagged_pair_consistency_sum_type e (consistencyRows intervalProjection2 em z)

lemma wt_first_weight_flags (c : J → Bool ⊕ CodeBit → F) (m : J → CombinedMaskIndex x → F) (b : Bool) :
    wt (fun j => firstWeightFlags c m (b, j)) = wt fun j => m j (.inl (.inl b)) * c j (.inl false) := by
  rw [wt_sum_type]
  exact (congrArg _ wt_zero).trans (add_zero _)
private lemma mul_eq_one_iff_both_eq_one {a b : F} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  revert a b
  decide

lemma wt_second_weight_flags (Y : squareCoords x → MaskPayloadIndex J T x w → F) (b : Bool) : wt (fun j => secondWeightFlags Y (b, j)) = ∑ κ, pairedFlagCount (Y κ) b := by
  rw [wt_sum_type, show (fun j => secondWeightFlags Y (b, Sum.inl j)) = fun _ => 0 from rfl, wt_zero, zero_add, weight_prod_eq_sum_weights]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [wt, pairedFlagCount, secondWeightFlags, Sum.elim_inr, mul_eq_one_iff_both_eq_one]

variable {A}
lemma first_stage_batched_box_rep (h0 : TrueBranchIndependent A) (h1 : HasSparseSupport A) (h2 : HasRowSplitGadget A D i p) :
    batchedBoxRep D i p (card J) 0 (fun z : BaseInputIndex J CodeBit x w → F => pairConsistencyIndicator (fun j => z (.inl j)) *
      indicator2 (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) (firstStageValue A) fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine batched_box_rep_add_weight_flags (f' := fun (z : BaseInputIndex J CodeBit x w → F) (a : J × (periodMatrix3 x w ⊕ TaggedSlotIndex x w) → F) => pairedRowProduct A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (j, k))
    (g := fun (z : BaseInputIndex J CodeBit x w → F) (a : J × (periodMatrix3 x w ⊕ TaggedSlotIndex x w) → F) => firstWeightFlags (fun j k => z (.inl (j, .inl k))) fun j k => a (j, .inl (.inl k))) ?_
  refine orbit_factor_expansion fun z => ?_
  refine (paired_rows_batched_box_rep h0 h1 h2 (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    fun j q => z (.inr (q.1, j, q.2))).congr (fun _ => ?_) fun _ k => ?_
  · simp only [equalHalvesIndicator, prod_boolIndicator]
    congr 1
    exact bool_indicator_congr ⟨fun h j k => h (j, k), fun h q => h q.1 q.2⟩
  · simp only [wt_first_weight_flags]
    exact sum_uncurry fun v => indicator2 ((fun b => wt fun j => v j (sideMaskIndex b) * z (.inl (j, .inl (.inl false)))) = k) *
      pairedRowProduct A _ _ _ v

lemma second_stage_batched_box_rep (h1 : HasSparseSupport A) (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ norm2 D (A b y) ≤ 2 ^ (2 * s))
    (h3 : HasLocalBoxRepresentations paddedTensor D (i + 1) p u m) :
    batchedBoxRep D (i + 1) p (card (squareCoords x) * u) (card J * (2 * s) + card (squareCoords x) * m)
      (fun z : (BaseInputIndex J CodeBit x w → F) × (FirstAuxIndex J x w → F) => firstStageValue A z.1 z.2)
      (fun z a => combinedStageValue A paddedTensor (Sum.elim (Sum.elim z.1 z.2) a) * pairConsistencyIndicator (taggedConsistencyRows intervalProjection2 em e (Sum.elim (Sum.elim z.1 z.2) a)))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  simp only [combinedStageValue, tagged_pair_consistency_eq, mul_assoc]
  refine batched_box_rep_add_weight_flags (f' := fun (z : (BaseInputIndex J CodeBit x w → F) × (FirstAuxIndex J x w → F)) (a : squareCoords x × MaskPayloadIndex J T x w → F) => firstFlagIndicator z.1 z.2 *
    (taggedFactorProduct A paddedTensor (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.1 (.inl (j, .inr k)))
      (fun j q => z.1 (.inr (q.1, j, q.2))) (fun j k => z.2 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inr k)))
      (fun κ k => a (κ, k)) *
      SupportedOnSelector intervalProjection2 em (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inl k))) fun κ k => a (κ, k)))
    (g := fun (_ : (BaseInputIndex J CodeBit x w → F) × (FirstAuxIndex J x w → F)) (a : squareCoords x × MaskPayloadIndex J T x w → F) => secondWeightFlags fun κ k => a (κ, k)) ?_
  refine orbit_factor_expansion fun z => ?_
  have h := batched_box_rep_mul_left (m' := 0) (labeled_tensor_batched_box_rep paddedTensor intervalProjection2 em (c := fun j k => z.1 (.inl (j, .inl k)))
    (y := fun j k => z.1 (.inl (j, .inr k))) (t := fun j q => z.1 (.inr (q.1, j, q.2))) h1 hA h3
    fun j k => z.2 (.inl (j, k))) (fun _ => firstFlagIndicator z.1 z.2) (fun _ => IsSign.varsInRange (IsSign.indicator2 _))
    fun _ => (norm_indicator_le_one _).trans (by norm_num)
  refine (h.mono le_rfl (zero_add _).le).congr (fun _ => rfl) fun _ k => ?_
  simp only [wt_second_weight_flags]
  exact sum_uncurry fun Y => indicator2 ((fun b => ∑ κ, pairedFlagCount (Y κ) b) = k) * (firstFlagIndicator z.1 z.2 *
    (taggedFactorProduct A paddedTensor _ _ _ _ _ Y * SupportedOnSelector intervalProjection2 em _ _ Y))

lemma selected_eq_implies_rows_and_flags_eq (z z' : CombinedInputIndex J CodeBit T x w → F) (h : (fun q => z (selectedCoordinate q)) = fun q => z' (selectedCoordinate q)) :
    (∀ j, taggedConsistencyRows intervalProjection2 em e z (j, .inl (.inl true)) = taggedConsistencyRows intervalProjection2 em e z' (j, .inl (.inl true))) ∧
    ∀ c j, z (.inl (.inr (.inr (c, j)))) = z' (.inl (.inr (.inr (c, j)))) ∧
      z (.inr (.inr (c, j))) = z' (.inr (.inr (c, j))) := by
  have H := congrFun h
  refine ⟨fun j => ?_, fun c j => ⟨H (.inr (.inr (.inl (c, j)))), H (.inr (.inr (.inr (c, j))))⟩⟩
  rcases j with ⟨_ | r, j⟩ | κ
  · exact H (.inl (.inl (j, .inl true)))
  · exact H (.inl (.inr (j, .inl r)))
  · exact H (.inr (.inl κ))

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
