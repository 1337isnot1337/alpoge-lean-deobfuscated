/- Reading edition
Defines grade copy factors and the copy filtration, relates them to grade exposure of a
tensor, shows nonvanishing under surjectivity, and shows the branch embedding restricts to
the full box product.
-/

module

public import P.Auxiliary.E.EmptyComponentTensorEntropyBoundsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorGrowth
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀]
  {D : PlanarGrowthData B}

def gradeCopyFactor (hz : Q D → Prop) :
    ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → sumFamily X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => indicator2 (x = h.1 v)
  | .inr q, h, x => indicator2 (q.isLeft → x.2 = h.2.2 (auxNode D q)) * indicator2 (hz q → x.1 = h.2.1 (auxNode D q))

def maskedGradedTensor (T₀ : StructuralData B Z₀ W₀ V X₀) (hz : Q D → Prop) :
    (∀ p, sumFamily X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  weightedProductSum (fun h => T₀ h.2.1 h.2.2 h.1) (gradeCopyFactor hz)

variable (T₀ : StructuralData B Z₀ W₀ V X₀)

theorem copy_left_eq_grade_sum (x : ∀ p, sumFamily X₀ (fun _ : Q D => Z₀ × W₀) p) : maskedGradedTensor T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, indicator2 (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [maskedGradedTensor, weightedProductSum, Fintype.sum_prod_type, Fintype.prod_sum_type, gradeCopyFactor, auxNode, Sum.elim_inl,
    Sum.isLeft_inl, Sum.isLeft_inr, eq_self_iff_true, Bool.false_eq_true, false_implies,
    true_implies, boolIndicator_true, mul_one, prod_const_one, Prod.ext_iff, forall_and, boolIndicator_and]
  simp only [prod_mul_distrib, prod_boolIndicator]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · simp only [eq_self_iff_true, implies_true, boolIndicator_true, one_mul]
    exact Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun w => by ring
  · exact fun ξ hξ => by simp [boolIndicator_of_false (mt funext hξ.symm)]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem node_tensor_eq_sum_indicator (x : ∀ p, sumFamily X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.exposeGrades D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, indicator2 (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  refine Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun w => ?_
  split_ifs with h
  · rw [boolIndicator_of_true h, one_mul]
  · rw [boolIndicator_of_false h, zero_mul]

def patchState {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, sumFamily Y (fun _ => M) p') → sumFamily Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.selectedPoint D.selectedPoint) q))

theorem pushed_grades_restrict_copy_all :
    RatRestricts (push (Sum.map id Sum.inl) (T₀.exposeGrades D.node)) (maskedGradedTensor (D := D) T₀ fun _ => True) := by
  have key (z : Z₀) : ∑ ι : Z₀, indicator2 (ι = z) = 1 := by simpa using sum_boolIndicator_eq_mul z fun _ => (1 : ℚ)
  refine (RatRestricts.sub' (T := maskedGradedTensor T₀ fun q => q.isLeft) patchState fun z => ?_).trans ?_
  · rw [copy_left_eq_grade_sum, AuxiliaryTheory.push, node_tensor_eq_sum_indicator] <;> rfl
  unfold maskedGradedTensor
  refine weightedProductSum_ratRestricts (Equiv.refl _) (fun _ => rfl) fun p => ?_
  rcases p with v | a | j | j
  iterate 2 exact Loc.reindex4 id fun _ _ _ => by simp [gradeCopyFactor]
  all_goals
    refine Loc.sum2 (τ := Z₀) (fun _ _ => 1) (fun y ι => (ι, (y : Z₀ × W₀).2)) fun _ _ _ => ?_
  all_goals simp [gradeCopyFactor, key]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem expose_grades_ne_zero (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.exposeGrades D.node ≠ 0 := by
  obtain ⟨z, w, ξ, h⟩ : ∃ z w ξ, T₀ z w ξ ≠ 0 := by simpa [funext_iff] using h0
  have key (z' : B → Z₀) (w' : B → W₀) : indicator2 (∀ a, (z (D.node a), w (D.node a)) =
      (z' (D.node a), w' (D.node a))) = indicator2 (w = w' ∧ z = z') :=
    boolIndicator_congr ⟨fun hh => ⟨funext (hD.forall.2 fun a => (Prod.mk.inj (hh a)).2),
      funext (hD.forall.2 fun a => (Prod.mk.inj (hh a)).1)⟩, fun ⟨h1, h2⟩ _ => by rw [h1, h2]⟩
  intro hc
  have e := congrFun hc fun | .inl v => ξ v | .inr a => (z (D.node a), w (D.node a))
  simp only [node_tensor_eq_sum_indicator, key, boolIndicator_and, mul_assoc, sum_boolIndicator_eq_mul_rev, Pi.zero_apply] at e
  exact h e

variable (t : Decoration D Z W) (T : StructuralData B Z W V X)

def fullBoxFactor : ∀ p, (∀ v, X v) × LabelAssignment t → sumFamily X (fun _ : Q D => CoordinatePair t × SegmentOutputs t) p → ℚ
  | .inl v, h, x => indicator2 (x = h.1 v)
  | .inr q, h, x => boxCoord t (IsSelected univ q) q (readCoordinate t q h.2) x.1 x.2

def act2 : (∀ p, sumFamily X (fun _ : Q D => CoordinatePair t × SegmentOutputs t) p) → ℚ :=
  weightedProductSum (fun h => nodeWeightedContraction t T h.2.1 h.1) (fullBoxFactor t)

def embedAuxFiber : ∀ p, sumFamily X t.auxFibers p → sumFamily X (fun _ : Q D => CoordinatePair t × SegmentOutputs t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x =>
    (Classical.arbitrary _, Function.update (Classical.arbitrary (SegmentOutputs t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem full_box_point_eq_indicator (a : D.A) (l l' : t.ExtendedLabel) (m : t.Db) (o : SegmentOutputs t) :
    boxCoord t (IsSelected univ (.inl a)) (.inl a) (l, m) (l', m) o = indicator2 (D.indexOf a = none → l' = l) := by
  cases h : D.indexOf a <;> simp [boxCoord, IsSelected, auxClass, h, post]

theorem weighted_label_sum_eq_reindexed_tensor (x : ∀ p, sumFamily X t.auxFibers p) :
    t.weightedLabelSum T x = act2 t T fun p => embedAuxFiber t p (x p) := by
  unfold Decoration.weightedLabelSum
  simp only [act2, weightedProductSum, Fintype.sum_prod_type, Fintype.prod_sum_type, fullBoxFactor, embedAuxFiber, readCoordinate,
    full_box_point_eq_indicator, first_endpoint_active_iff, second_endpoint_not_active, mem_univ, box_coord_of_active, box_coord_of_inactive, not_false_eq_true, post,
    Function.update_self, Prod.mk.injEq, eq_self_iff_true, true_and]
  simp only [prod_boolIndicator]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · refine Fintype.sum_congr _ _ fun l => ?_
    rw [Fintype.sum_eq_single fun j => x (.inr (.inr (.inr j)))]
    · simp only [eq_self_iff_true, implies_true, boolIndicator_true, one_mul, mul_one, nodeWeightedContraction]
      split_ifs with hc
      · rw [boolIndicator_of_true hc]; ring
      · rw [boolIndicator_of_false hc]; ring
    · exact fun m hm => by simp [boolIndicator_of_false (mt funext hm.symm)]
  · exact fun ξ hξ => by simp [boolIndicator_of_false (mt funext hξ.symm)]

theorem aux_tensor_restrict_full_box : RatRestricts (t.weightedLabelSum T) (act2 t T) := RatRestricts.sub' (embedAuxFiber t) (weighted_label_sum_eq_reindexed_tensor t T)

end AuxiliaryTheory.PlanarValuation.TensorGrowth
