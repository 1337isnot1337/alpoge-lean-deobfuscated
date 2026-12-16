/- Reading edition
Shifts transitionWeights for scaleWindow ⊆ S, splits pairedWindowLift with endpoint
support into branches, and proves SaturatedFiltration from O.Lift and Base g.
-/

module

public import P.PrimeCoordinates.T.TaggedMatrixLimitSplitting

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.TaggedMatrixLimits2
open MetricCone CompleteCATZeroSpace PrimeCoordinates PrimeCoordinates.DigitPartitions
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l η' l' : ℝ} {D : WeightedSupportSystem W} {G : LevelFunction W j}
variable {leftWeight2 rightWeight3 : ℝ → ℝ≥0} {S : Set ℝ}

theorem transitionWeights_sub_branch_cut (hb : BranchWeights p η' l' leftWeight2 rightWeight3) (h' : PrimeCoordinates.WindowParams p η' l') (hA : scaleWindow η' l' ⊆ S) (i : ℕ) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    transitionWeights η l j (branchWeightThreshold p l') (S.indicator leftWeight2) i μ - doubleLowerThreshold η' l' = transitionWeights η l j (upperThreshold η' l') (tentWeight η' l') i μ ∧
      transitionWeights η l j (branchWeightThreshold p l') (S.indicator rightWeight3) i μ - doubleLowerThreshold η' l' = transitionWeights η l j (upperThreshold η' l') 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have plus : S.indicator leftWeight2 μ - doubleLowerThreshold η' l' = tentWeight η' l' μ := by
    by_cases hS : μ ∈ S
    · rwa [Set.indicator_of_mem hS]
    · have z : tentWeight η' l' μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hS (hA ((h'.tentWeight_bound_and_pos_iff μ).2.1 e)))
      simp [hS, z]
  have minus : S.indicator rightWeight3 μ - doubleLowerThreshold η' l' = 0 := by
    by_cases hS : μ ∈ S <;> simp [hS, tsub_eq_zero_of_le v₁]
  rw [threePointTotalThreshold_eq_upper_add_lower h']
  by_cases hw : μ ∈ scaleWindow η l
  · rcases lt_trichotomy i j with lt | rfl | gt
    · simp [transitionWeights, windowIndicator, ite_apply, hw, lt, lt.ne]
    · simp [transitionWeights, windowIndicator, ite_apply, hw, plus, minus]
    · simp [transitionWeights, windowIndicator, ite_apply, hw, gt.ne', gt.not_gt]
  · by_cases i₀ : i = 0 <;> simp [transitionWeights, windowIndicator, ite_apply, hw, i₀, plus, minus]

variable [W.IsDense]
variable (D) in
theorem pairedLift_box_endpoint_eq_branches (hb : BranchWeights p η' l' leftWeight2 rightWeight3) (h : PrimeCoordinates.WindowParams p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 X Y)) :
    c • pairedWindowLift D η l j X Y ⊞₂ projectiveEndpointSupport D η l j (S.indicator fun _ => l'.toNNReal) (zeroTwoThreePoints p) X Y (6 : ZMod p) =
      transitionDigitSum D η l j c (S.indicator leftWeight2) (digitLinearCombo 1 6 X Y) ⊞₂ transitionDigitSum D η l j c (S.indicator rightWeight3) (digitLinearCombo 1 2 X Y) := by
  have hw : MeasurableSet (scaleWindow η l) := measurableSet_Ioo
  have hComboPairUniform := nondegenerate_combo_pair one_ne_zero 6 hE
  have e : digitLinearCombo (-4) 1 Y (digitLinearCombo 1 6 X Y) = digitLinearCombo 1 2 X Y := funext fun ω => by
    simp only [digitLinearCombo, Equiv.apply_symm_apply]
    congr 1
    module
  have hNondegNeg := nondegenerate_combo_pair (neg_ne_zero.2 (four_ne_zero2 h)) 1 (nondegenerate_pair_swap hComboPairUniform)
  rw [e] at hNondegNeg
  have hPairSwap := nondegenerate_pair_swap hNondegNeg
  obtain ⟨u, u', -⟩ := uniform_pair_iff.1 hPairSwap
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0
  have hω : ∀ i, isAdmissibleWeight p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [window_indicator_admissible η l, isAdmissibleWeight.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, isAdmissibleWeight p a → ∀ i, isAdmissibleWeight p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, isAdmissibleWeight.const 0]
  have hEvalEq : ∀ a : ℝ → ℝ≥0, transitionWeights η l j c a = c • ω +
      ((fun i => if i = 0 then a * (1 - windowIndicator η l) else 0) + fun i => if i = j then a * windowIndicator η l else 0) := fun a => by
    funext i
    rw [transitionWeights, add_assoc]
    simp [ω]
  have V : pairedWindowLift D η l j X Y = weightedDigitConeSum D (j + 1) ω (digitLinearCombo 1 6 X Y) ⊞₂ weightedDigitConeSum D (j + 1) ω (digitLinearCombo 1 2 X Y) := by
    rw [pairedWindowLift, windowDigitSum, weighted_digit_sum_up j.le_succ (fun _ => window_indicator_admissible η l) (uniform_pair_iff.1 hE).1,
      weighted_digit_sum_up j.le_succ (fun _ => window_indicator_admissible η l) (uniform_pair_iff.1 hE).2.1,
      ← weighted_digit_sum_combo_eq D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, box_comm, box_comm (weightedDigitConeSum D _ ω (digitLinearCombo 1 6 X Y)),
      ← e, weighted_digit_sum_combo_eq D hω hω (fun _ _ _ => le_rfl) (nondegenerate_pair_swap hComboPairUniform) (neg_ne_zero.2 (four_ne_zero2 h)) 1]
  have p₁ := hb.hp.indicator3 (hS.diff hw)
  have p₂ := hb.hm.indicator3 (hS.diff hw)
  have p₃ := hb.hp.indicator3 (hS.inter hw)
  have p₄ := hb.hm.indicator3 (hS.inter hw)
  have hc : ∀ i, isAdmissibleWeight p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, isAdmissibleWeight p (γ i)) → (∀ i, isAdmissibleWeight p (δ i)) → ∀ i, isAdmissibleWeight p ((γ + δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [transitionDigitSum, transitionDigitSum, hEvalEq, hEvalEq]
  simp only [indicator_mul_window]
  rw [(weighted_digit_sum_add_split D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) hPairSwap).1,
    (weighted_digit_sum_add_split D (one p₁) (one p₂) (one p₃) (one p₄) hPairSwap).1,
    (weighted_digit_sum_linear_and_gram hω hω c u).2.1, (weighted_digit_sum_linear_and_gram hω hω c u').2.1, ← smul_box, ← V,
    weightedDigitSum_single D j.succ_pos _ u, weightedDigitSum_single D j.succ_pos _ u', weightedDigitSum_single D j.lt_succ_self _ u,
    weightedDigitSum_single D j.lt_succ_self _ u', projectiveEndpointSupport, (indicator_mul_window _ _).1, (indicator_mul_window _ _).2,
    hb.fibre_interp_indicator_eq_box_add D (hS.diff hw) (nondegenerate_slot_pair hE j.succ_pos), hb.fibre_interp_indicator_eq_box_add D (hS.inter hw) (nondegenerate_slot_pair hE j.lt_succ_self),
    slot_digitLinearCombo _ _ _ _ j.succ_pos, slot_digitLinearCombo _ _ _ _ j.succ_pos, slot_digitLinearCombo _ _ _ _ j.lt_succ_self, slot_digitLinearCombo _ _ _ _ j.lt_succ_self]
  rfl

variable {O : GrowthActionCompatibility D η l G} (h : PrimeCoordinates.WindowParams p η l) (hG : Good D η l j G)
include h hG
theorem saturated_of_lift_base (hb : BranchWeights p η' l' leftWeight2 rightWeight3) (hS : MeasurableSet S) {x : LevelFunction W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g : LinearGroup p j} (hg : Base g) :
    SaturatedFiltration O (branchWeightThreshold p l') (S.indicator leftWeight2) (S.indicator rightWeight3) (fibreInterp p (zeroTwoThreePoints p)
      (projectivePairSum x (fun E => l'.toNNReal • G.up (j + 1) E) (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1))) (6 : ZMod p)) := by
  have hE := nondegenerate_basis_pair g zero_ne_one
  have ny := symmetric_smul (O.lift_up_zero h hG).symmetric2 l'.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), Invariant2 (pair2 (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1)))
      (projectivePairSum x (fun E => l'.toNNReal • G.up (j + 1) E) (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1)) v) := fun v =>
    (fixed_box_of_eqv hx.symmetric2.eqv ny.eqv (nondegenerate_shear hE v).1).mono (nondegenerate_shear hE v).2.1
  refine ⟨((stabilizer_fixed_closed_projective_op _).fib _ _ _ fun v _ => fix v).mono hg.of_determined, matches_growth_of_subFamily_eq h hG hg.sp ?_, ?_, ?_, ?_⟩
  · have := EventuallyMatchesGrowth.eval2 h hG (zeroTwoThreePoints p) (fun v _ => (hx.matchesGrowth_and_image_eq h hG g v).1) (6 : ZMod p)
    convert this using 1
    rw [indicatorWeight_pair zero_ne_one, branchWeightThreshold, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.inducedMap_fibreInterp h hG, hb.fibreInterp_pencilLine_six _ _ _ _ (generator_forms_independent g zero_ne_one) S hS, hg.pencilLine_six_eq_single_zero, hg.pencilLine_two_eq_single_one,
      generator_pair_eq_graph O h hG g zero_ne_one, generatorSum_eq_of_span_eq h hG g 1 _ _ hg.sp, ← generator_pair_eq_graph O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.controlledApprox_fibreInterp h hG hE (zeroTwoThreePoints p) (card_zeroTwoThree h).ge (six_not_mem_zeroTwoThree h)).1
    have n₂ := controlled_approx_prefix_sum_of_unit D (by linarith [h.seven_le_p]) hE (isUnit_pencilMatrix h)
      (transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := branchWeightThreshold p l') (hb.hp.indicator3 hS))
      (transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := branchWeightThreshold p l') (hb.hm.indicator3 hS))
    have e := (digitSum_change_basis_and_expand (W := W) (nondegenerate_fin_two hE) _ (isUnit_pencilMatrix h)).1
    rw [familyPrefixPartitionSum, familyPrefixPartitionSum, finsetBoxSum_split_pair, finsetBoxSum_split_pair, hg.coordLinearCombination_pencil_zero, hg.coordLinearCombination_pencil_one] at e
    rw [pairedLift_box_endpoint_eq_branches D hb h hS _ hE, familyPrefixPartitionSum, finsetBoxSum_split_pair] at n₁
    rw [hg.coordLinearCombination_pencil_zero, hg.coordLinearCombination_pencil_one] at n₂
    simp only [pencilMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, basePDigit_zero_one, digit_zero_cast_val] at n₂
    rw [basePairPrefixSum, e]
    exact controlled_trans n₁ (controlled_symm n₂)
  · obtain ⟨-, hInput2Uniform, iA⟩ := uniform_pair_iff.1 (nondegenerate_input_and_two (p := p) (j := j))
    have i := iA.mono hg.of_determined fun _ _ e => e
    have u₃ := uniform_pair_iff.2 ⟨hE, hInput2Uniform, i⟩
    obtain ⟨hForm0Uniform, -, iX⟩ := uniform_pair_iff.1 (u₃.comp (uniform_fibers_equiv (Equiv.prodAssoc _ _ _)) :
      Uniform2 (pair2 (evenLinearForm (basisImage g 0)) (pair2 (evenLinearForm (basisImage g 1)) (inputCoord p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := exists_renaming_conditional_perm hForm0Uniform iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, evenLinearForm (basisImage g 0) (τ.1.symm ω) = evenLinearForm (basisImage g 0) ω + inputCoord p j 2 ω := congrFun t₁
    have hEvenFormInvariant : ∀ ω, evenLinearForm (basisImage g 1) (τ.1.symm ω) = evenLinearForm (basisImage g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have hInputCoordFixed : rename2 τ (inputCoord p j 2) = inputCoord p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, hInputCoordFixed, ?_⟩
    · rw [hg.input_zero_eq_six_combo]; funext ω; simp only [Function.comp_apply, tX, hEvenFormInvariant]; ring
    · rw [hg.input_one_eq_two_combo]; funext ω; simp only [Function.comp_apply, tX, hEvenFormInvariant]; ring
    rw [box_comm, branchWeightThreshold, ← projective_op_box_indep_partition hInput2Uniform i.symm _ _ fun v _ => fix v]
    refine (fixed_set_closed_projective_op {τ}).fib _ _ _ (fun v hFiberMem _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hFiberMem
    obtain ⟨hShearedPairUniform, fL, -⟩ := nondegenerate_shear hE (s : OnePoint (ZMod p))
    obtain ⟨hProjFormUniform, hCompanionUniform, -⟩ := uniform_pair_iff.1 hShearedPairUniform
    have hRenameProjectiveForm : rename2 τ (projectiveForm (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1)) (s : OnePoint (ZMod p))) =
        fun ω => projectiveForm (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1)) (s : OnePoint (ZMod p)) ω + inputCoord p j 2 ω := by
      funext ω; simp only [projectiveForm, Function.comp_apply, tX, hEvenFormInvariant]; ring
    rw [e, Function.Embedding.coeFn_mk, projectivePairSum, smul_box2, smul_box2, hx.symmetric2.eqv τ _ hProjFormUniform, ny.eqv τ _ hCompanionUniform, smul_comm, smul_partitionElement τ hInput2Uniform.1,
      hInputCoordFixed, hRenameProjectiveForm, show rename2 τ (projectiveCompanion (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1)) (s : OnePoint (ZMod p))) = _ from funext hEvenFormInvariant,
      box_comm (x _), box_comm (x _)]
    exact box_shift_absorb hx.symmetric2.eqv hx.le (uniform_pair_iff.2 ⟨hShearedPairUniform, hInput2Uniform, i.mono fL fun _ _ e => e⟩) (ny.inFixedPolar _ hCompanionUniform)
      (ny.eqv.invariant_of_uniform hCompanionUniform)

end AuxiliaryTheory.CoordinateModels.TaggedMatrixLimits2
