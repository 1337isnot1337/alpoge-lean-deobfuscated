/- Reading edition
Uses restrictions between component tensors and copy tensors to identify the initial
valuation with total node entropy and bound the decrease for a single component.
-/

module

public import P.Auxiliary.E.ExtendedPositionHalfPerimeterBounds

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors
variable {B Z W V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {D : PlanarGrowthData B}
  (t : Decoration D Z W)

theorem sum_nodeEntropy_eq : ∑ b, t.nodeEntropy b = ∑ b, halfSupportIntegral2 (D.nodePoints b) * Real.log (Fintype.card t.ExtendedLabel) +
    ∑ j, D.segmentLength j * Real.log (Fintype.card t.Db) := by
  simp only [Decoration.nodeEntropy, sum_add_distrib, ← mul_sum, ← sum_mul, sum_fiberwise]
  ring

theorem copies_ratRestrict_empty :
    RatRestricts (tensor2 (combinedTensor (fun _ : B => t.ExtendedLabel) fun b => indexSet V fun q : Q D => q.isLeft ∧ auxNode D q = b)
      (combinedTensor (fun _ : D.J => t.Db) fun j => indexSet V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (int_matrix_ext_of_mod_mul_vec t V ∅) := by
  rw [combinedTensor, combinedTensor, tensor_weightedProductSum]
  refine weightedProductSum_ratRestricts (Equiv.refl _) (fun _ => one_mul _) ?_
  rintro (v | q)
  · exact Loc.reindex4 (fun _ => Classical.arbitrary _) fun h _ x => by simp [selectedBoxFactor, isComparisonPoint]
  have hf : ∀ (h : LabelAssignment t) (k : CoordinatePair t), selectedBoxFactor t V ∅ (.inr q) h (k, Classical.arbitrary _) = indicator2 (k = readCoordinate t q h) :=
    fun h k => box_coord_of_inactive t (not_selected_empty q) ..
  rcases q with a | j | j
  · exact Loc.readCoordinate (readCoordinate t (.inl a)) _ (fun x k => indicator2 (x.1 (D.node a) = k.1)) (fun h _ => hf h)
      fun h _ x => by simp [readCoordinate, auxNode, isComparisonPoint]
  · exact Loc.readCoordinate (readCoordinate t (.inr (.inl j))) _ (fun x k => indicator2 (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [readCoordinate, isComparisonPoint]
  · exact Loc.readCoordinate (readCoordinate t (.inr (.inr j))) _ (fun x k => indicator2 (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [readCoordinate, isComparisonPoint]

theorem empty_component_tensor_ne_zero : int_matrix_ext_of_mod_mul_vec t V ∅ ≠ 0 :=
  (copies_ratRestrict_empty t).ne_zero_of_ne_zero (tensor_ne_zero (multiCopy_ne_zero _ _) (multiCopy_ne_zero _ _))

theorem sum_nodeEntropy_le_val_empty (F : Flat) (y : V → EuclideanPlane) :
    ∑ b, t.nodeEntropy b ≤ F.val (mkLabeled (int_matrix_ext_of_mod_mul_vec t V ∅) (D.extendedPositions y)) := by
  have h := F.upper_companion (copies_ratRestrict_empty t) (D.extendedPositions y)
  rw [F.mul _ _ _ (multiCopy_ne_zero _ _) (multiCopy_ne_zero _ _), val_multiCopy, val_multiCopy] at h
  simpa only [extendedPositions_image_indexSet, left_node_image_eq_nodePoints, halfPerimeter_segment_endpoints, sum_nodeEntropy_eq] using h

def IsComplementarySelection (H : Finset D.C) : Q D → Prop
  | .inr (.inr j) => D.component3 j ∈ H
  | q => ¬IsSelected H q

def componentFactor (H : Finset D.C) : V ⊕ Q D → LabelAssignment t × SegmentOutputs t → CoordinatePair t × SegmentOutputs t → ℚ
  | .inl _, _, _ => 1
  | .inr (.inl a), h, x => boxCoord t (IsSelected H (.inl a)) (.inl a) (readCoordinate t (.inl a) h.1) x.1 x.2
  | .inr (.inr (.inl j)), h, x =>
    indicator2 (x.2 j = h.2 j) * if D.component3 j ∈ H then 1 else indicator2 (x.1 = readCoordinate t (.inr (.inl j)) h.1)
  | .inr (.inr (.inr j)), h, x => indicator2 (x.1 = readCoordinate t (.inr (.inr j)) h.1) *
    if D.component3 j ∈ H then t.η j (h.1.1 (D.segmentNode j)) (h.2 j) (h.1.2 j) else 1

omit [Fintype B] [DecidableEq B] in
theorem first_endpoint_active_iff {H : Finset D.C} {j : D.J} : IsSelected H (.inr (.inl j)) ↔ D.component3 j ∈ H := by simp [IsSelected, auxClass]

omit [Fintype B] [DecidableEq B] in
theorem second_endpoint_not_active {H : Finset D.C} {j : D.J} : ¬IsSelected H (.inr (.inr j)) := by simp [IsSelected, auxClass]

omit [DecidableEq V] in
theorem component_tensor_eq_product_sum (H : Finset D.C) : int_matrix_ext_of_mod_mul_vec t V H = weightedProductSum (fun _ => 1) (componentFactor t H) := by
  funext x
  simp only [int_matrix_ext_of_mod_mul_vec, weightedProductSum, one_mul, Fintype.sum_prod_type (α₁ := LabelAssignment t)]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_eq_single (fun j => (x (.inr (.inr (.inl j)))).2 j) fun o ho => ?_]
  · simp only [Fintype.prod_sum_type, selectedBoxFactor, componentFactor, Sum.elim_inl, Sum.elim_inr, ← prod_mul_distrib]
    congr 2
    refine prod_congr rfl fun j _ => ?_
    rw [box_coord_of_inactive t second_endpoint_not_active]
    by_cases hj : D.component3 j ∈ H
    · simp [box_coord_of_active t (first_endpoint_active_iff.2 hj), hj, post, readCoordinate, mul_comm]
    · simp [box_coord_of_inactive t (mt first_endpoint_active_iff.1 hj), hj]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j)))) (by simp [componentFactor, boolIndicator_of_false hj.symm])

theorem component_tensor_ratRestricts_copies (H : Finset D.C) :
    RatRestricts (int_matrix_ext_of_mod_mul_vec t V H) (tensor2 (tensor2 (combinedTensor (fun _ : B => t.ExtendedLabel) fun b => indexSet V fun q : Q D => IsComplementarySelection H q ∧ auxNode D q = b)
      (combinedTensor (fun _ : D.J => t.Db) fun j => indexSet V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.component3 j ∉ H ∧ q = .inr (.inl j))))
      (combinedTensor t.Dc fun j => indexSet V fun q : Q D => q = .inr (.inl j) ∨ (D.component3 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [component_tensor_eq_product_sum, combinedTensor, combinedTensor, combinedTensor, tensor_weightedProductSum, tensor_weightedProductSum]
  refine weightedProductSum_ratRestricts (Equiv.refl _) (fun _ => by simp) fun p => ?_
  refine Loc.of_equivalence_indicator (prod_equivalence (prod_equivalence (agreement_equivalence _ p) (agreement_equivalence _ p))
    (agreement_equivalence _ p)) id (componentFactor t H p) ?_ (fun h _ y => by rw [boolIndicator_and, boolIndicator_and]; rfl) fun _ _ _ => rfl
  rintro h h' ⟨⟨hl, hm⟩, hc⟩
  funext x
  rcases p with v | a | j | j
  · rfl
  · by_cases ha : IsSelected H (.inl a)
    · simp [componentFactor, box_coord_of_active t ha, post]
    · simp [componentFactor, readCoordinate, hl (D.node a) (inr_mem_indexSet_iff.2 ⟨ha, rfl⟩)]
  · have hcj := hc j (by simp)
    by_cases hj : D.component3 j ∈ H
    · simp [componentFactor, hj, hcj]
    · simp [componentFactor, readCoordinate, hj, hcj, hm j (by simp [hj]), hl (D.segmentNode j) (inr_mem_indexSet_iff.2 ⟨mt first_endpoint_active_iff.1 hj, rfl⟩)]
  · have hMAtJ := hm j (by simp)
    by_cases hj : D.component3 j ∈ H
    · simp [componentFactor, readCoordinate, hj, hMAtJ, hc j (by simp [hj]), hl (D.segmentNode j) (inr_mem_indexSet_iff.2 ⟨hj, rfl⟩)]
    · simp [componentFactor, readCoordinate, hj, hMAtJ]

theorem val_component_tensor_le (F : Flat) (y : V → EuclideanPlane) (H : Finset D.C) :
    F.val (mkLabeled (int_matrix_ext_of_mod_mul_vec t V H) (D.extendedPositions y)) ≤
      ∑ b, halfSupportIntegral2 (indexPosition D '' {q | IsComplementarySelection H q ∧ auxNode D q = b}) * Real.log (Fintype.card t.ExtendedLabel) +
        ∑ j, D.segmentLength j * Real.log (Fintype.card t.Db) - ∑ j with D.component3 j ∈ H,
          D.segmentLength j * (Real.log (Fintype.card t.Db) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.upper_companion (component_tensor_ratRestricts_copies t H) _).trans ?_
  rw [F.mul _ _ _ (tensor_ne_zero (multiCopy_ne_zero _ _) (multiCopy_ne_zero _ _)) (multiCopy_ne_zero _ _),
    F.mul _ _ _ (multiCopy_ne_zero _ _) (multiCopy_ne_zero _ _), val_multiCopy, val_multiCopy, val_multiCopy, add_assoc, add_sub_assoc,
    sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  simp only [extendedPositions_image_indexSet]
  refine add_le_add le_rfl (sum_le_sum fun j _ => le_of_eq ?_)
  by_cases hj : D.component3 j ∈ H
  · simp only [hj, not_true, false_and, or_false, true_and, halfPerimeter_single_index, halfPerimeter_segment_endpoints, ite_true]
    ring
  · simp only [hj, not_false_iff, false_and, or_false, true_and, halfPerimeter_single_index, or_comm (a := _ = Sum.inr (Sum.inr j)),
      halfPerimeter_segment_endpoints, ite_false]
    ring

variable {ε γ₀ : ℝ} (hD : D.Good ε γ₀)
include hD

theorem val_empty_le_sum_nodeEntropy (F : Flat) (y : V → EuclideanPlane) :
    F.val (mkLabeled (int_matrix_ext_of_mod_mul_vec t V ∅) (D.extendedPositions y)) ≤ ∑ b, t.nodeEntropy b := by
  refine (val_component_tensor_le t F y ∅).trans ?_
  simp only [notMem_empty, filter_false, sum_empty, sub_zero, sum_nodeEntropy_eq]
  exact add_le_add (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (halfPerimeter_node_subset_le hD fun _ h => h.2)
    (Real.log_natCast_nonneg _)) le_rfl

omit [Fintype B] in
theorem singleton_halfPerimeter_le_sub_weight (i : D.C) :
    halfSupportIntegral2 (indexPosition D '' {q | IsComplementarySelection {i} q ∧ auxNode D q = D.indexNode i}) ≤ halfSupportIntegral2 (D.nodePoints (D.indexNode i)) - D.clusterWeight i := by
  refine le_trans (halfPerimeter_mono ?_ ((Set.toFinite _).union (Set.toFinite _)).isBounded) (hD.rem i)
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact .inl ⟨a, ⟨hq.2, fun h => hq.1 (selected_singleton_iff.2 h)⟩, rfl⟩
  · exact .inl ⟨D.selectedPoint j, ⟨hq.2, fun h => hq.1 (selected_singleton_iff.2 ((hD.hIndexOfEdge j).symm.trans h))⟩, rfl⟩
  · exact .inr ⟨j, mem_singleton.1 hq.1, rfl⟩

theorem val_singleton_le_sub_componentEntropy (F : Flat) (y : V → EuclideanPlane) (i : D.C) :
    F.val (mkLabeled (int_matrix_ext_of_mod_mul_vec t V {i}) (D.extendedPositions y)) ≤ ∑ b, t.nodeEntropy b - t.componentEntropy i := by
  refine (val_component_tensor_le t F y {i}).trans ?_
  have h : ∑ b, halfSupportIntegral2 (indexPosition D '' {q | IsComplementarySelection {i} q ∧ auxNode D q = b}) ≤ ∑ b, halfSupportIntegral2 (D.nodePoints b) - D.clusterWeight i := by
    rw [← add_sum_erase _ _ (mem_univ (D.indexNode i)), ← add_sum_erase _ _ (mem_univ (D.indexNode i))]
    have := sum_le_sum (s := univ.erase (D.indexNode i)) fun b _ =>
      halfPerimeter_node_subset_le (r := fun q => IsComplementarySelection {i} q ∧ auxNode D q = b) hD fun _ h => h.2
    linarith [singleton_halfPerimeter_le_sub_weight hD i]
  have := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg (Fintype.card t.ExtendedLabel))
  simp only [mem_singleton, sum_nodeEntropy_eq, Decoration.componentEntropy, ← sum_mul]
  linarith

end AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors
