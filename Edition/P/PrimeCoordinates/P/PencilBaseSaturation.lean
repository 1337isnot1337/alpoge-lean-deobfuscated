/- Reading edition
Under WindowParams, finds Base g equating 6, 2 pencil sums to basisVector 0, 1. For
dense W, Good G and BranchWeights, fibreInterp at 6 maps a lift to SaturatedFiltration.
-/

module

public import P.PrimeCoordinates.T.TransvectionsAndRouteSlots
public import P.PrimeCoordinates.T.ThresholdBranchWeights
public import P.PrimeCoordinates.G.GrowthLiftFibreInterpolation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l : ℝ}

theorem digit_zero_cast_val (c : ZMod p) : basePDigit p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have : c.val < p ^ (j + 1) := (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [basePDigit, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem basePDigit_zero_one : basePDigit p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  simpa [ZMod.val_one] using digit_zero_cast_val (p := p) (j := j) 1
theorem reduce_coeffs_add (a b : LevelVector p j) : reduceCoeffs (a + b) = reduceCoeffs a + reduceCoeffs b := Finsupp.ext fun l => digit_zero_add (a l) (b l)
theorem reduce_coeffs_smul (c : ZMod (p ^ (j + 1))) (a : LevelVector p j) : reduceCoeffs (c • a) = basePDigit p 0 c • reduceCoeffs a :=
  Finsupp.ext fun l => digit_zero_mul c (a l)
theorem generator_forms_independent (g : LinearGroup p j) {a b : ℕ} (h : a ≠ b) : LinearIndependent (ZMod p) ![reduceCoeffs (basisImage g a), reduceCoeffs (basisImage g b)] := by
  obtain ⟨c, -, hc, -⟩ := exists_surjective_group_reduction (p := p) (n := j)
  have := (linear_independent_basis_pair (p := p) h).map' (c g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  funext i
  fin_cases i <;> simp [← hc, reduce_coeffs_basis]
theorem reduce_basis_image_ne_zero (g : LinearGroup p j) (a : ℕ) : reduceCoeffs (basisImage g a) ≠ 0 := (generator_forms_independent g a.succ_ne_self.symm).ne_zero 0
omit [Fact p.Prime] in
theorem determined_of_mem_subFamily {g : LinearGroup p j} {a b : ℕ} {x : LevelVector p j} (h : x ∈ SubFamily g {a, b}) :
    determinedBy (evenLinearForm x) (pair2 (evenLinearForm (basisImage g a)) (evenLinearForm (basisImage g b))) := by
  rw [SubFamily, Finset.coe_pair, Set.image_pair, Submodule.mem_span_pair] at h
  obtain ⟨c, c', rfl⟩ := h
  rw [evenLinearForm, linear_form_add, linear_form_smul, linear_form_smul]
  exact determined_comp (pair2 (evenLinearForm (basisImage g a)) (evenLinearForm (basisImage g b))) fun y => c * y.1 + c' * y.2

abbrev liftDigit (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def pencilMatrix (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, liftDigit j (6 : ZMod p); 1, liftDigit j (2 : ZMod p)]
theorem isUnit_six_sub_two (h : WindowParams p η l) : IsUnit (liftDigit j (6 : ZMod p) - liftDigit j (2 : ZMod p)) := by
  rw [isUnit_iff_digit_zero_ne_zero]
  intro e
  have := digit_zero_add (liftDigit j (6 : ZMod p) - liftDigit j (2 : ZMod p)) (liftDigit j (2 : ZMod p))
  rw [e, sub_add_cancel, digit_zero_cast_val, digit_zero_cast_val] at this
  exact four_ne_zero2 h (by linear_combination this)
theorem isUnit_pencilMatrix (h : WindowParams p η l) : IsUnit (pencilMatrix p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, pencilMatrix, Matrix.det_fin_two_of]
  simpa using (isUnit_six_sub_two h).neg

structure Base (g : LinearGroup p j) : Prop where
  six : basisImage g 0 + liftDigit j (6 : ZMod p) • basisImage g 1 = basisVector 0
  two : basisImage g 0 + liftDigit j (2 : ZMod p) • basisImage g 1 = basisVector 1
  sp : SubFamily g {0, 1} = SubFamily 1 {0, 1}

theorem exists_base (h : WindowParams p η l) : ∃ g : LinearGroup p j, Base g := by
  obtain ⟨k, hk⟩ := exists_basis_extension (p := p) (n := j)
    ![basisVector 0 + liftDigit j (6 : ZMod p) • basisVector 1, basisVector 0 + liftDigit j (2 : ZMod p) • basisVector 1] (by
      have : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : CoordSpace p) + (6 : ZMod p) • Finsupp.single 1 1,
          Finsupp.single 0 1 + (2 : ZMod p) • Finsupp.single 1 1] := by
        rw [LinearIndependent.pair_iff]
        intro s t e
        have e₀ : s + t = 0 := by simpa using DFunLike.congr_fun e 0
        have e₁ : s * 6 + t * 2 = 0 := by simpa using DFunLike.congr_fun e 1
        have : s = 0 := (mul_eq_zero.1 (by linear_combination e₁ - 2 * e₀ : 4 * s = 0)).resolve_left (four_ne_zero2 h)
        exact ⟨this, by simpa [this] using e₀⟩
      convert this using 1
      funext i
      fin_cases i <;> simp only [reduce_coeffs_add, reduce_coeffs_smul, reduce_coeffs_basis, digit_zero_cast_val, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]) Fin.valEmbedding
  have six : basisImage k⁻¹ 0 + liftDigit j (6 : ZMod p) • basisImage k⁻¹ 1 = basisVector 0 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 0).symm
  have two : basisImage k⁻¹ 0 + liftDigit j (2 : ZMod p) • basisImage k⁻¹ 1 = basisVector 1 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 1).symm
  refine ⟨k⁻¹, six, two, subFamily_eq_of_mutual_mem ?_ ?_⟩
  · obtain ⟨u, hu⟩ := isUnit_six_sub_two (j := j) h
    have m₁ : basisImage k⁻¹ 1 ∈ SubFamily (1 : LinearGroup p j) {0, 1} := by
      have : basisImage k⁻¹ 1 = (u⁻¹ : (ZMod (p ^ (j + 1)))ˣ).1 • (basisVector 0 - basisVector 1) := by
        rw [← six, ← two, add_sub_add_left_eq_sub, ← sub_smul, ← hu, smul_smul, Units.inv_mul, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (sub_mem (basisImage_mem_subFamily 1 (l := 0) (by simp)) (basisImage_mem_subFamily 1 (l := 1) (by simp)))
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨eq_sub_of_add_eq six ▸ sub_mem (basisImage_mem_subFamily 1 (l := 0) (by simp)) (Submodule.smul_mem _ _ m₁), m₁⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨show basisVector 0 ∈ _ from six ▸ add_mem (basisImage_mem_subFamily _ (by simp)) (Submodule.smul_mem _ _ (basisImage_mem_subFamily _ (by simp))),
      show basisVector 1 ∈ _ from two ▸ add_mem (basisImage_mem_subFamily _ (by simp)) (Submodule.smul_mem _ _ (basisImage_mem_subFamily _ (by simp)))⟩

namespace Base
variable {g : LinearGroup p j} (hg : Base g)
include hg
theorem input_zero_eq_six_combo : inputCoord p j 0 = fun ω => evenLinearForm (basisImage g 0) ω + liftDigit j (6 : ZMod p) * evenLinearForm (basisImage g 1) ω := by
  rw [inputCoord, ← hg.six, evenLinearForm, linear_form_add, linear_form_smul]
theorem input_one_eq_two_combo : inputCoord p j 1 = fun ω => evenLinearForm (basisImage g 0) ω + liftDigit j (2 : ZMod p) * evenLinearForm (basisImage g 1) ω := by
  rw [inputCoord, ← hg.two, evenLinearForm, linear_form_add, linear_form_smul]
theorem coordLinearCombination_pencil_zero : coordLinearCombination (pencilMatrix p j 0) ![evenLinearForm (basisImage g 0), evenLinearForm (basisImage g 1)] = inputCoord p j 0 := by
  rw [hg.input_zero_eq_six_combo]; funext ω; simp [coordLinearCombination, pencilMatrix]
theorem coordLinearCombination_pencil_one : coordLinearCombination (pencilMatrix p j 1) ![evenLinearForm (basisImage g 0), evenLinearForm (basisImage g 1)] = inputCoord p j 1 := by
  rw [hg.input_one_eq_two_combo]; funext ω; simp [coordLinearCombination, pencilMatrix]
theorem of_determined : determinedBy (pair2 (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1))) (digitCoordPair p j 0 1) := fun a b e =>
  Prod.ext (determined_of_mem_subFamily (g := 1) (hg.sp ▸ basisImage_mem_subFamily g (by simp)) a b e) (determined_of_mem_subFamily (g := 1) (hg.sp ▸ basisImage_mem_subFamily g (by simp)) a b e)
theorem pencilLine_six_eq_single_zero : pencilLine p (reduceCoeffs (basisImage g 0)) (reduceCoeffs (basisImage g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  rw [← reduce_coeffs_basis (j := j), ← hg.six, reduce_coeffs_add, reduce_coeffs_smul, digit_zero_cast_val]; rfl
theorem pencilLine_two_eq_single_one : pencilLine p (reduceCoeffs (basisImage g 0)) (reduceCoeffs (basisImage g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  rw [← reduce_coeffs_basis (j := j), ← hg.two, reduce_coeffs_add, reduce_coeffs_smul, digit_zero_cast_val]; rfl
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem nondegenerate_reassociate {a : SampleDomain → Γ} {b : SampleDomain → Δ} {c : SampleDomain → Θ} (h : Uniform2 (pair2 (pair2 a b) c)) : Uniform2 (pair2 b (pair2 a c)) :=
  nondegenerate_comp_bijective h (f := fun x => (x.1.2, x.1.1, x.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => ((x.2.1, x.1), x.2.2), fun _ => rfl, fun _ => rfl⟩)

theorem box_shift_absorb [W.IsDense] [AddCommGroup Γ] {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • partitionValue W E) {L A : SampleDomain → Γ} {Y : SampleDomain → Δ} (h : Uniform2 (pair2 (pair2 L Y) A)) {y : W.M.F}
    (hN : InFixedPolar y) (hy : Invariant2 Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • partitionValue W A = (y ⊞₂ x L) ⊞₂ ϱ • partitionValue W A := by
  obtain ⟨-, u, i⟩ := uniform_pair_iff.1 (nondegenerate_reassociate h)
  obtain ⟨hNondegenerate9, hUniformA, -⟩ := uniform_pair_iff.1 u
  have hScaledPair : Invariant2 (pair2 L A) (ϱ • partitionValue W A) := ((stabilizer_fixed_closed_subcone A).1.smul ϱ _ (partitionElement_fixedByStabilizer hUniformA.1)).mono (snd_factors_through_pair L A)
  rw [← (dist_box_and_assoc_of_indep i hN hy ((hx.invariant_of_uniform (uniform_pair_iff.1 (nondegenerate_pair_add_left u)).1).mono
      (determined_comp (pair2 L A) fun x => x.1 + x.2)) hScaledPair).2,
    ← (dist_box_and_assoc_of_indep i hN hy ((hx.invariant_of_uniform hNondegenerate9).mono (fst_factors_through_pair L A)) hScaledPair).2, hle L A u]
end Shift

variable {D : WeightedSupportSystem W} {G : LevelFunction W j}
structure SaturatedFiltration (O : GrowthActionCompatibility D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : Invariant2 (digitCoordPair p j 0 1) u
  matches_pair_growth : EventuallyMatchesGrowth G 1 (indicatorWeight3 {0, 1} c) u
  inducedMap : O.inducedMap u = c • (O.G' (basisVector 0) ⊞₂ O.G' (basisVector 1)) ⊞₂ (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  degree_sum_approx : ControlledApprox (basePairPrefixSum W j) u (transitionDigitSum D η l j c a (inputCoord p j 0) ⊞₂ transitionDigitSum D η l j c a' (inputCoord p j 1))
  shift : ∃ τ : RenamingGroup, rename2 τ (inputCoord p j 0) = (fun ω => inputCoord p j 0 ω + inputCoord p j 2 ω) ∧
    rename2 τ (inputCoord p j 1) = (fun ω => inputCoord p j 1 ω + inputCoord p j 2 ω) ∧ rename2 τ (inputCoord p j 2) = inputCoord p j 2 ∧
    τ • (c • partitionValue W (inputCoord p j 2) ⊞₂ u) = c • partitionValue W (inputCoord p j 2) ⊞₂ u

theorem nondegenerate_input_and_two : Uniform2 (pair2 (digitCoordPair p j 0 1) (inputCoord p j 2)) :=
  ((generalPosition_pair zero_ne_one).pair2 (generalPosition_inputCoord 2) (by simp [pairIndexSet, evenPairIndex_inj])).uniform

variable [W.IsDense] (O : GrowthActionCompatibility D η l G) (h : WindowParams p η l) (hG : Good D η l j G)
include h hG
theorem generator_pair_eq_graph (g : LinearGroup p j) {a b : ℕ} (hab : a ≠ b) : O.G' (basisImage g a) ⊞₂ O.G' (basisImage g b) = O.inducedMap (transformedGrowthSum G g {a, b}) := by
  rw [transformedGrowthSum, finsetBoxSum_pair hab]
  exact (map_preserves_cone_geometry h hG O.T (mem_growth_closure_of_matches ((O.lift_up_zero h hG).single_coordinate_condition h hG g a))
    (mem_growth_closure_of_matches ((O.lift_up_zero h hG).single_coordinate_condition h hG g b))).2.1.symm

variable {O}
theorem saturated_of_lift_base {leftWeight2 rightWeight3 : ℝ → ℝ≥0} (hb : BranchWeights p η l leftWeight2 rightWeight3) {S : Set ℝ} (hS : MeasurableSet S) {x : LevelFunction W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : LinearGroup p j} (hg : Base g) :
    SaturatedFiltration O (branchWeightThreshold p l) (S.indicator leftWeight2) (S.indicator rightWeight3) (fibreInterp p (zeroTwoThreePoints p)
      (projectivePairSum x (fun E => l.toNNReal • G.up (j + 1) E) (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1))) (6 : ZMod p)) := by
  have hE := nondegenerate_basis_pair g zero_ne_one
  have ny := symmetric_smul (O.lift_up_zero h hG).symmetric2 l.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), Invariant2 (pair2 (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1)))
      (projectivePairSum x (fun E => l.toNNReal • G.up (j + 1) E) (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1)) v) := fun v =>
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
      (transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := branchWeightThreshold p l) (hb.hp.indicator3 hS))
      (transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := branchWeightThreshold p l) (hb.hm.indicator3 hS))
    have e := (digitSum_change_basis_and_expand (W := W) (nondegenerate_fin_two hE) _ (isUnit_pencilMatrix h)).1
    rw [familyPrefixPartitionSum, familyPrefixPartitionSum, finsetBoxSum_split_pair, finsetBoxSum_split_pair, hg.coordLinearCombination_pencil_zero, hg.coordLinearCombination_pencil_one] at e
    rw [hb.pairedWindowLift_box_endpoint_eq D h hS _ hE, familyPrefixPartitionSum, finsetBoxSum_split_pair] at n₁
    rw [hg.coordLinearCombination_pencil_zero, hg.coordLinearCombination_pencil_one] at n₂
    simp only [pencilMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, basePDigit_zero_one, digit_zero_cast_val] at n₂
    rw [basePairPrefixSum, e]
    exact controlled_trans n₁ (controlled_symm n₂)
  · obtain ⟨-, hUniformInput2, iA⟩ := uniform_pair_iff.1 (nondegenerate_input_and_two (p := p) (j := j))
    have i := iA.mono hg.of_determined fun _ _ e => e
    have u₃ := uniform_pair_iff.2 ⟨hE, hUniformInput2, i⟩
    obtain ⟨hUniformForm0, -, iX⟩ := uniform_pair_iff.1 (u₃.comp (uniform_fibers_equiv (Equiv.prodAssoc _ _ _)) :
      Uniform2 (pair2 (evenLinearForm (basisImage g 0)) (pair2 (evenLinearForm (basisImage g 1)) (inputCoord p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := exists_renaming_conditional_perm hUniformForm0 iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, evenLinearForm (basisImage g 0) (τ.1.symm ω) = evenLinearForm (basisImage g 0) ω + inputCoord p j 2 ω := congrFun t₁
    have hEvenFormInvariant : ∀ ω, evenLinearForm (basisImage g 1) (τ.1.symm ω) = evenLinearForm (basisImage g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have hInputCoordFixed : rename2 τ (inputCoord p j 2) = inputCoord p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, hInputCoordFixed, ?_⟩
    · rw [hg.input_zero_eq_six_combo]; funext ω; simp only [Function.comp_apply, tX, hEvenFormInvariant]; ring
    · rw [hg.input_one_eq_two_combo]; funext ω; simp only [Function.comp_apply, tX, hEvenFormInvariant]; ring
    rw [box_comm, branchWeightThreshold, ← projective_op_box_indep_partition hUniformInput2 i.symm _ _ fun v _ => fix v]
    refine (fixed_set_closed_projective_op {τ}).fib _ _ _ (fun v hFiberMem _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hFiberMem
    obtain ⟨hNondegenerate9, fL, -⟩ := nondegenerate_shear hE (s : OnePoint (ZMod p))
    obtain ⟨hUniformProjForm, hUniformCompanion, -⟩ := uniform_pair_iff.1 hNondegenerate9
    have hRenameProjectiveForm : rename2 τ (projectiveForm (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1)) (s : OnePoint (ZMod p))) =
        fun ω => projectiveForm (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1)) (s : OnePoint (ZMod p)) ω + inputCoord p j 2 ω := by
      funext ω; simp only [projectiveForm, Function.comp_apply, tX, hEvenFormInvariant]; ring
    rw [e, Function.Embedding.coeFn_mk, projectivePairSum, smul_box2, smul_box2, hx.symmetric2.eqv τ _ hUniformProjForm, ny.eqv τ _ hUniformCompanion, smul_comm, smul_partitionElement τ hUniformInput2.1,
      hInputCoordFixed, hRenameProjectiveForm, show rename2 τ (projectiveCompanion (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1)) (s : OnePoint (ZMod p))) = _ from funext hEvenFormInvariant,
      box_comm (x _), box_comm (x _)]
    exact box_shift_absorb hx.symmetric2.eqv hx.le (uniform_pair_iff.2 ⟨hNondegenerate9, hUniformInput2, i.mono fL fun _ _ e => e⟩) (ny.inFixedPolar _ hUniformCompanion)
      (ny.eqv.invariant_of_uniform hUniformCompanion)

end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
