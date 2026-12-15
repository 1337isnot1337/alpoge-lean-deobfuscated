/- Reading edition
Builds the initial labelled state and its weighted contraction, shows it is a rational
restriction of the growth tensor, and bounds its valuation by node entropies plus
logarithmic label-set costs.
-/

module

public import P.Auxiliary.E.EmptyComponentTensorEntropyBoundsPart2
public import P.Auxiliary.A.AgreementIndicatorValuationCostsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorGrowth
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]
  {D : PlanarGrowthData B} (t : Decoration D Z W) (T : StructuralData B Z W V X) (T₀ : StructuralData B Z₀ W₀ V X₀) (s : B → Finset Z₀)

variable (Z₀ W₀) in
abbrev InitialLabel : Type := W₀ × (Z₀ → t.ExtendedLabel) × Option Z₀

def optionalNodeGrade (D : PlanarGrowthData B) (b : B) (ι : Z₀) : Option Z₀ := if D.pt b = true then some ι else none

variable (Z₀ W₀) in
def initialLabelSet (b : B) : Finset (InitialLabel Z₀ W₀ t) := univ ×ˢ univ ×ˢ if D.pt b = true then univ else {none}

def initialContraction : (∀ p, sumFamily (fun v => X v × X₀ v) (fun _ : D.A => InitialLabel Z₀ W₀ t) p) → ℚ :=
  ((T.tensor2 T₀).attachLabels D.node (initialLabelSet Z₀ W₀ t)).weightedContraction (fun b z => (t.u b (z.2.2.1 z.1.2) z.1.1, z.2.1))
    fun b z => t.θ b (z.2.2.1 z.1.2) z.1.1 * indicator2 (z.1.2 ∈ s b) * indicator2 (z.2.2.2 = optionalNodeGrade D b z.1.2)

variable (X X₀ Z₀ W₀) in
abbrev InitialState : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (B → Z₀ → t.ExtendedLabel)

def initialNodeLabel (h : InitialState Z₀ W₀ X X₀ t) (b : B) : InitialLabel Z₀ W₀ t :=
  (h.1.2.2 b, h.2 b, optionalNodeGrade D b (h.1.2.1 b))

def initialWeight (h : InitialState Z₀ W₀ X X₀ t) : ℚ :=
  indicator2 (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    nodeWeightedContraction t T (fun b => h.2 b (h.1.2.1 b)) fun v => (h.1.1 v).1)

def initialFactor : ∀ p, InitialState Z₀ W₀ X X₀ t → sumFamily (fun v => X v × X₀ v) (fun _ : Q D => InitialLabel Z₀ W₀ t) p → ℚ
  | .inl v, h, x => indicator2 (x = h.1.1 v)
  | .inr q, h, x => indicator2 (q.isLeft → x = initialNodeLabel t h (auxNode D q))

def restrictToOriginalCoordinate {Y : V → Type} {M : Type} : ∀ p : V ⊕ D.A,
    sumFamily Y (fun _ : Q D => M) (Sum.map id Sum.inl p) → sumFamily Y (fun _ : D.A => M) p
  | .inl _, x => x
  | .inr _, x => x

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem attachLabels_eq_indicator_mul {A M : Type} (node : A → B) (choices : B → Finset M) (z : B → Z × M) (w : B → W)
    (x : ∀ p, sumFamily X (fun _ : A => M) p) : T.attachLabels node choices z w x =
      indicator2 ((∀ b, (z b).2 ∈ choices b) ∧ ∀ a, x (.inr a) = (z (node a)).2) *
        T (fun b => (z b).1) w fun v => x (.inl v) := by
  simp only [StructuralData.attachLabels, indicator2]
  split_ifs <;> simp

private theorem mem_initialLabelSet (b : B) (w : W₀) (l : Z₀ → t.ExtendedLabel) (ι : Z₀) :
    (w, l, optionalNodeGrade D b ι) ∈ initialLabelSet Z₀ W₀ t b := by
  unfold initialLabelSet optionalNodeGrade; split_ifs <;> simp

theorem initial_product_sum_eq_contraction (x : ∀ p, sumFamily (fun v => X v × X₀ v) (fun _ : Q D => InitialLabel Z₀ W₀ t) p) :
    weightedProductSum (initialWeight t T T₀ s) (initialFactor t) x =
      initialContraction t T T₀ s fun p => restrictToOriginalCoordinate p (x (Sum.map id Sum.inl p)) := by
  rw [initialContraction, StructuralData.weightedContraction]
  refine Eq.trans ?_ (Fintype.sum_of_injective
    (fun (i : (((B → Z₀) × (B → W₀)) × (B → Z₀ → t.ExtendedLabel)) × (B → Z)) b =>
      ((i.2 b, i.1.1.1 b), i.1.1.2 b, i.1.2 b, optionalNodeGrade D b (i.1.1.1 b))) (fun i j h => ?_) _ _
      (fun z hz => ?_) fun _ => rfl)
  · simp only [weightedProductSum, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single (fun v => x (.inl v)) fun otherVec hxv =>
      sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
        obtain ⟨v, hCoordNe⟩ := Function.ne_iff.1 hxv
        rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (boolIndicator_of_false fun e => hCoordNe e.symm), zero_mul,
          mul_zero]]
    refine sum_congr rfl fun z0 _ => sum_congr rfl fun innerIdx _ => sum_congr rfl fun l _ => ?_
    simp only [initialWeight, nodeWeightedContraction, StructuralData.weightedContraction, mul_sum, sum_mul]
    refine sum_congr rfl fun outerIdx _ => ?_
    simp [attachLabels_eq_indicator_mul, StructuralData.tensor2, AuxiliaryTheory.tensor2, restrictToOriginalCoordinate, mem_initialLabelSet, Fintype.prod_sum_type, initialFactor, initialNodeLabel, auxNode,
      prod_mul_distrib, prod_boolIndicator, Sum.forall]
    ring
  · obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := i
    obtain ⟨⟨⟨a', b'⟩, c'⟩, d'⟩ := j
    simp only [funext_iff, Prod.mk.injEq, forall_and] at h ⊢
    exact ⟨⟨⟨h.1.2, h.2.1⟩, h.2.2.1⟩, h.1.1⟩
  · obtain ⟨b, hb⟩ : ∃ b, (z b).2.2.2 ≠ optionalNodeGrade D b (z b).1.2 := by
      by_contra! H
      exact hz ⟨(((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1),
        fun b => (z b).1.1),
        funext fun b => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (H b).symm))⟩
    rw [prod_eq_zero (mem_univ b) (by rw [boolIndicator_of_false hb, mul_zero]), zero_mul]

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem log_initialLabelSet_card_le {b : B} (hb : ¬D.pt b = true) : Real.log (initialLabelSet Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.ExtendedLabel) := by
  rw [initialLabelSet, if_neg hb]
  simp only [card_product, card_univ, card_singleton, mul_one, Fintype.card_fun, Nat.cast_mul,
    Nat.cast_pow]
  rcases (Fintype.card W₀).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, zero_mul, Real.log_zero, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · rw [Real.log_mul (Nat.cast_pos.2 h).ne' (pow_ne_zero _ (Nat.cast_pos.2 Fintype.card_pos).ne'),
      Real.log_pow]

def coordinateLabel {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, sumFamily Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def initialAgreementFactor (p : V ⊕ Q D) (h : InitialState Z₀ W₀ X X₀ t)
    (x : sumFamily (fun v => X v × X₀ v) (fun _ : Q D => InitialLabel Z₀ W₀ t) p) : ℚ :=
  initialFactor t p h x * indicator2 (∀ b, p ∈ indexSet V (fun q => auxNode D q = b) → coordinateLabel p x = some (initialNodeLabel t h b))

def input_bound_double_exp (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] :
    (V ⊕ Q D → D.J → Z₀ → t.Db) → ℚ :=
  combinedTensor (fun _ : D.J => Z₀ → t.Db) fun j => indexSet V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def splitInitialState : CombinedTensorIndex Z₀ W₀ X X₀ t ≃ InitialState Z₀ W₀ X X₀ t × (D.J → Z₀ → t.Db) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem initial_tensor_ratRestricts :
    RatRestricts (growthTensor t T T₀ s ∅) (tensor2 (weightedProductSum (initialWeight t T T₀ s) (initialAgreementFactor t)) (input_bound_double_exp t Z₀ V)) := by
  rw [input_bound_double_exp, combinedTensor, tensor_weightedProductSum]
  refine weightedProductSum_ratRestricts (splitInitialState t) (fun h => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.reindex4 (fun y => (y, fun _ _ => Classical.arbitrary _)) fun h _ y => by
      simp [growthFactor, initialAgreementFactor, initialFactor, isComparisonPoint, splitInitialState]
  refine Loc.of_equivalence_indicator (prod_equivalence eq_equivalence (agreement_equivalence
    (fun j => indexSet V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (initialNodeLabel t (splitInitialState t h).1 (auxNode D q), (splitInitialState t h).2))
    (fun y o => indicator2 (q.isLeft → o.1.2 = y.1.1) * indicator2 (IsGradeExposed ∅ q → some o.1.1 = y.1.2.2) *
      indicator2 (o.2.1 = fun ι => readCoordinate t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_
    (fun h _ y => ?_) fun h _ o => ?_
  · rintro ⟨y, l⟩ ⟨y', l'⟩ ⟨h1, hl⟩
    simp only [isComparisonPoint] at h1 hl
    subst h1
    rcases q with a | j | j <;> simp [readCoordinate, hl]
  · simp only [initialAgreementFactor, initialFactor, coordinateLabel, inr_mem_indexSet_iff, Option.some_inj, ← boolIndicator_and]
    exact boolIndicator_congr ⟨fun k => ⟨k.1.2 _ rfl, k.2⟩,
      fun k => ⟨⟨fun _ => k.1, fun b hb => hb ▸ k.1⟩, k.2⟩⟩
  · have hg : IsGradeExposed ∅ q → (initialNodeLabel t (splitInitialState t h).1 (auxNode D q)).2.2 = some (h.1.2.1 (auxNode D q)) :=
      fun hH => if_pos (hH.resolve_left (not_selected_empty q)).2
    simp only [growthFactor, gen, indexed_box_of_inactive t (not_selected_empty q)]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (boolIndicator_congr (imp_congr_right fun hH => by
      rw [hg hH, Option.some_inj]))) (congrArg (fun k => indicator2 (o.2.1 = k)) (funext fun ι => by
        rcases q with a | j | j <;> rfl))

variable {ε γ₀ Φ : ℝ} (hD : D.Good ε γ₀) (F : Flat) (y : V → EuclideanPlane)
include hD

omit [Fintype B] [DecidableEq V] in
theorem node_positions_nonempty (b : B) : (indexSet V fun q : Q D => q.isLeft ∧ auxNode D q = b).Nonempty := by
  obtain ⟨a, rfl⟩ := hD.jet_block_map_eq_top b
  exact ⟨.inr (.inl a), inr_mem_indexSet_iff.2 ⟨rfl, rfl⟩⟩

theorem val_initial_tensor_le [Fintype W]
    (hΦ : HasLabelCostBound F.toTensorValuation (T.tensor2 T₀) y D.node D.pos Φ fun b => halfSupportIntegral2 (D.nodePoints b))
    (h0 : growthTensor t T T₀ s ∅ ≠ 0) : F.val (mkLabeled (growthTensor t T T₀ s ∅) (D.extendedPositions y)) ≤
      Φ + (∑ b, halfSupportIntegral2 (D.nodePoints b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.nodeEntropy b := by
  have hres := initial_tensor_ratRestricts t T T₀ s
  have hK : weightedProductSum (initialWeight t T T₀ s) (initialAgreementFactor t) ≠ 0 := fun h =>
    hres.ne_zero_of_ne_zero h0 (by rw [h]; funext; simp [tensor2])
  have hf : ∀ b, ∀ u ∈ indexSet V (fun q : Q D => q.isLeft ∧ auxNode D q = b), ∀ (h : InitialState Z₀ W₀ X X₀ t) x,
      initialFactor t u h x ≠ 0 → coordinateLabel u x = some (initialNodeLabel t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_indexSet v)
    · obtain ⟨hl, rfl⟩ := inr_mem_indexSet_iff.1 hu
      exact congrArg some (of_boolIndicator_ne_zero hx hl)
  have hL : initialContraction t T T₀ s ≠ 0 := fun h => ne_zero_of_agreement_sum_ne_zero (node_positions_nonempty hD)
    (fun b => indexSet_mono fun q h => h.2) hf hK (funext fun z => by rw [initial_product_sum_eq_contraction, h]; rfl)
  obtain ⟨N, hN, v1⟩ : ∃ N ≤ (0 : ℝ), F.val (mkLabeled (weightedProductSum (initialWeight t T T₀ s) (initialAgreementFactor t)) (D.extendedPositions y)) ≤
      F.val (mkLabeled (weightedProductSum (initialWeight t T T₀ s) (initialFactor t)) (D.extendedPositions y)) + N := by
    refine ⟨_, mul_nonpos_iff.2 (.inr ⟨sum_nonpos fun b _ => ?_, Real.log_natCast_nonneg _⟩),
      val_agreement_product_sum_le F _ _ (fun _ => coordinateLabel) (fun b h => some (initialNodeLabel t h b)) (node_positions_nonempty hD)
        (fun b => indexSet_mono fun q h => h.2) hf⟩
    rw [extendedPositions_image_indexSet, extendedPositions_image_indexSet, left_node_image_eq_nodePoints]
    linarith [halfPerimeter_node_subset_le hD (r := fun q => auxNode D q = b) fun _ h => h]
  have v3 := F.val_le_of_factorization (Sum.map id Sum.inl) (weightedProductSum (initialWeight t T T₀ s) (initialFactor t)) (initialContraction t T T₀ s)
    (fun _ _ => 1) restrictToOriginalCoordinate (fun z => by rw [initial_product_sum_eq_contraction]; simp) (D.extendedPositions y)
  rw [show D.extendedPositions y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from
    funext fun p => by cases p <;> rfl] at v3
  have hValLe : F.val (mkLabeled (initialContraction t T T₀ s) (Sum.elim y D.pos)) ≤
      Φ + ∑ b, halfSupportIntegral2 (D.nodePoints b) * Real.log (initialLabelSet Z₀ W₀ t b).card := hΦ _ _ _ _ hL
  have hEntropySum : ∑ b, halfSupportIntegral2 (D.nodePoints b) * Real.log (initialLabelSet Z₀ W₀ t b).card ≤
      ∑ b, (halfSupportIntegral2 (D.nodePoints b) * Real.log (Fintype.card W₀) +
        Fintype.card Z₀ * (halfSupportIntegral2 (D.nodePoints b) * Real.log (Fintype.card t.ExtendedLabel))) :=
    sum_le_sum fun b _ => by
      by_cases hb : D.pt b = true
      · simp [hD.hPtZero2 b hb]
      · nlinarith [log_initialLabelSet_card_le (Z₀ := Z₀) (W₀ := W₀) t hb, halfPerimeter_nonneg (nodePoints_bounded (D := D) b)]
  rw [sum_add_distrib] at hEntropySum
  have v6 : F.val (mkLabeled (input_bound_double_exp t Z₀ V) (D.extendedPositions y)) =
      ∑ j, (Fintype.card Z₀ : ℝ) * (D.segmentLength j * Real.log (Fintype.card t.Db)) := by
    rw [input_bound_double_exp, val_multiCopy]
    exact sum_congr rfl fun j _ => by
      rw [extendedPositions_image_indexSet, halfPerimeter_segment_endpoints, Fintype.card_fun, Nat.cast_pow, Real.log_pow]; ring
  rw [sum_nodeEntropy_eq, sum_mul, mul_add, mul_sum, mul_sum]
  linarith [F.upper_companion hres (D.extendedPositions y),
    F.val_prod_le_add (weightedProductSum (initialWeight t T T₀ s) (initialAgreementFactor t)) (input_bound_double_exp t Z₀ V) (D.extendedPositions y)]

end AuxiliaryTheory.PlanarValuation.TensorGrowth
