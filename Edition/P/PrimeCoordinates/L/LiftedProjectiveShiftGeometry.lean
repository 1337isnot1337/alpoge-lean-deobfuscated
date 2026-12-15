/- Reading edition
Computes the images and squared norms of lifted projective shifts and their
interpolations, then reduces their distance comparison to one involving weighted
filtrations.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportF
public import P.PrimeCoordinates.P.ProjectiveInterpolationOrthogonality
public import P.PrimeCoordinates.G.GeneratorPencilsAndCoordinateRenaming

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveLifts
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

theorem finsetBoxSum_pair {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (u : ℕ → X) :
    coneSum ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  have perm := Finset.toList_insert (a := 0) (s := ({1} : Finset ℕ)) (by simp)
  rw [Finset.toList_singleton] at perm
  rcases List.perm_pair.1 perm with e | e <;> simp [coneSum, e, box_comm]
abbrev twoCoordinateWeight (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)
private theorem two_coordinate_weight_apply (ϱ : ℝ≥0) (i : ℕ) : twoCoordinateWeight ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := by
  rcases i with _ | _ | i <;> simp
abbrev generatorPencil (g : LinearGroup p j) (s : OnePoint (ZMod p)) : CoordSpace p := pencilLine p (reduceCoeffs (survives g 0)) (reduceCoeffs (survives g 1)) s
abbrev scaledShiftFamily (q y : LevelFunction W (j + 1)) (g : LinearGroup p j) : OnePoint (ZMod p) → W.M.F := component2 q y (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1))
theorem generator_pencil_ne_zero (g : LinearGroup p j) (s) : generatorPencil g s ≠ 0 := pencil_line_ne_zero (generator_forms_independent g) s
theorem EventuallyMatchesGrowth.mem_growth_matching_closure {g : LinearGroup p j} {β} {u : W.M.F} (hu : EventuallyMatchesGrowth G g β u) : u ∈ growthMatchingClosure G g := subset_closure ⟨β, hu⟩

variable [W.IsDense] (O : GrowthActionCompatibility D η l G) (h : Orthogonal2 p η l) (hG : Good D η l j G)
abbrev V' (g : LinearGroup p j) : O.T.N.F := O.G' (survives g 0) ⊞₂ O.G' (survives g 1)
abbrev IsFiberStable (g : LinearGroup p j) : O.T.N.F → Prop := OrthogonalToBoth (O.G' (survives g 0)) (O.lowerSumExcept g 0) (O.G' (survives g 1)) (O.lowerSumExcept g 1)
include h hG
theorem up_successor_equivariant : Eqv (G.up (j + 1)) := (hG.up_properties h j.le_succ).1.eqv
theorem eq_zero_of_zsmul_eq_zero (g : LinearGroup p j) : ExplicitAbc (O.G' (survives g 0)) (O.lowerSumExcept g 0) (O.G' (survives g 1)) (O.lowerSumExcept g 1) :=
  ⟨(O.adapted_growth_cancellation_and_gram h hG g 0).1, (O.adapted_growth_cancellation_and_gram h hG g 1).1,
    ((O.adapted_growth_cancellation_and_gram h hG g 0).1.compatible_iff_inner_add_eq_zero _).1 ((O.adapted_growth_cancellation_and_gram h hG g 0).2 _ (isAdapted_of_fixed_other_indices (up_successor_equivariant h hG) g)).1⟩
theorem weighted_form_orthogonal_to_pair (g : LinearGroup p j) {γ} (hγ : isAdmissibleWeight p γ) {d : CoordSpace p} (hd : d ≠ 0) : IsFiberStable O g (O.Z.F γ d) :=
  ⟨((O.adapted_growth_cancellation_and_gram h hG g 0).1.compatible_iff_inner_add_eq_zero _).1 (O.lowElement_cancels_and_orthogonal h hG hγ g 0 hd).1,
    ((O.adapted_growth_cancellation_and_gram h hG g 1).1.compatible_iff_inner_add_eq_zero _).1 (O.lowElement_cancels_and_orthogonal h hG hγ g 1 hd).1⟩
theorem graph_orthogonal_of_avoids_level {y : W.M.F} (hy : AvoidsLevelCoordinates p j y) : IsFiberStable O 1 (O.inducedMap y) :=
  ⟨((O.adapted_growth_cancellation_and_gram h hG 1 0).1.compatible_iff_inner_add_eq_zero _).1 ((O.adapted_growth_cancellation_and_gram h hG 1 0).2 _ (AvoidsLevelCoordinates.agreeOff hy 0)).1,
    ((O.adapted_growth_cancellation_and_gram h hG 1 1).1.compatible_iff_inner_add_eq_zero _).1 ((O.adapted_growth_cancellation_and_gram h hG 1 1).2 _ (AvoidsLevelCoordinates.agreeOff hy 1)).1⟩
theorem lift_smul_up_zero (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.lift_up_zero h hG).smul h hG ϱ
private theorem pair_sum_eq_graph_growth_sum (g : LinearGroup p j) : V' O g = O.inducedMap (transformedGrowthSum G g {0, 1}) := by
  rw [transformedGrowthSum, finsetBoxSum_pair]
  exact (map_preserves_cone_geometry h hG O.T (EventuallyMatchesGrowth.mem_growth_matching_closure ((O.lift_up_zero h hG).single_coordinate_condition h hG g 0))
    (EventuallyMatchesGrowth.mem_growth_matching_closure ((O.lift_up_zero h hG).single_coordinate_condition h hG g 1))).2.1.symm
theorem pair_sum_norm_sq (g : LinearGroup p j) : norm2 (V' O g) ^ 2 = 2 * (j * dyadicScale η) := by
  have one : ∀ i, norm2 (O.G' (survives g i)) ^ 2 = j * dyadicScale η := fun i => by
    have mem := EventuallyMatchesGrowth.mem_growth_matching_closure ((O.lift_up_zero h hG).single_coordinate_condition h hG g i)
    rw [← inner_self, (map_preserves_cone_geometry h hG O.T mem mem).2.2, (O.lift_up_zero h hG).gramEq _ (nondegenerate_lifted_coord g i), NNReal.coe_one, one_mul]
  rw [normOf_box_sq, one, one, ((O.adapted_growth_cancellation_and_gram h hG g 0).2 _ (isAdapted_of_fixed_other_indices (up_successor_equivariant h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : LevelFunction W (j + 1)}
theorem lifted_shift_growth_and_image (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (g : LinearGroup p j) (s) : EventuallyMatchesGrowth G g (twoCoordinateWeight ϱ) (scaledShiftFamily q q' g s) ∧
    O.inducedMap (scaledShiftFamily q q' g s) = O.Z.F γ (generatorPencil g s) ⊞₂ O.Z.F γ' (generatorPencil g (companionPoint s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', f⟩ := exists_projective_generator_change g s
  have m := hq.single_coordinate_condition h hG g' 0
  have m' := hq'.single_coordinate_condition h hG g' 1
  have ind := generator_forms_independent g'
  rw [scaledShiftFamily, component2, ← f.line, ← f.lineCombine]
  refine ⟨(m.box h hG m').congr h hG (weightedSum_eq_of_span_eq h hG g' g _ _ f.span ϱ _ _ (two_coordinate_weight_apply ϱ) (two_coordinate_weight_apply ϱ)), ?_⟩
  rw [GrowthActionCompatibility.inducedMap, (map_preserves_cone_geometry h hG O.T (EventuallyMatchesGrowth.mem_growth_matching_closure m) (EventuallyMatchesGrowth.mem_growth_matching_closure m')).2.1]
  refine (congrArg₂ _ (hq.map_eval_of_reduction_ne_zero h hG (ind.ne_zero 0)) (hq'.map_eval_of_reduction_ne_zero h hG (ind.ne_zero 1))).trans ?_
  refine ((eq_zero_of_zsmul_eq_zero O h hG g').box_translation_interchange (weighted_form_orthogonal_to_pair O h hG g' hq.weight3 (ind.ne_zero 0))
    (weighted_form_orthogonal_to_pair O h hG g' hq'.weight3 (ind.ne_zero 1)) ϱ).trans ?_
  rw [pair_sum_eq_graph_growth_sum O h hG, ← generatorSum_eq_of_span_eq h hG g' g _ _ f.span, ← pair_sum_eq_graph_growth_sum O h hG, generatorPencil, generatorPencil, ← f.dist0Eq, ← f.dist1Eq]
  rfl
theorem single_lift_shift_growth_and_image (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (s) :
    EventuallyMatchesGrowth G g (twoCoordinateWeight ϱ) (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.inducedMap (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (generatorPencil g s) ⊞₂ ϱ • V' O g := by
  simpa only [embed_base_eq_zero _ (generator_pencil_ne_zero g _), box_zero] using lifted_shift_growth_and_image h hG hq (lift_smul_up_zero O h hG ϱ) g s
abbrev ratIndicator (O : GrowthActionCompatibility D η l G) (γ : ℝ → ℝ≥0) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := fibreInterp p C fun v => O.Z.F γ (generatorPencil g v)
theorem rat_indicator_orthogonal_to_pair (hγ : isAdmissibleWeight p γ) (g : LinearGroup p j) (C) (s) : IsFiberStable O g (ratIndicator O γ g C s) :=
  (eq_zero_of_zsmul_eq_zero O h hG g).orthogonal_to_both_projective_op (fun v _ => weighted_form_orthogonal_to_pair O h hG g hγ (generator_pencil_ne_zero g v)) s
theorem interpolated_shift_mem_and_image (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    fibreInterp p C (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g) s ∈ growthMatchingClosure G g ∧
    O.inducedMap (fibreInterp p C (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g) s) =
      ratIndicator O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (single_lift_shift_growth_and_image h hG hq g v).1
  refine ⟨EventuallyMatchesGrowth.mem_growth_matching_closure (EventuallyMatchesGrowth.eval2 h hG C mem s), (map_projective_evaluation h hG O.T C mem s).trans ?_⟩
  rw [projective_op_congr C s fun v _ => (single_lift_shift_growth_and_image h hG hq g v).2]
  exact (eq_zero_of_zsmul_eq_zero O h hG g).projective_op_pair_shift (fun v _ => weighted_form_orthogonal_to_pair O h hG g hq.weight3 (generator_pencil_ne_zero g v)) ϱ s
theorem split (hq : O.Lift ϱ γ q) (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, AvoidsLevelCoordinates p j (y v)) (s) :
    fibreInterp p C (fun v => scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      fibreInterp p C (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ fibreInterp p C y s := by
  have T := eq_zero_of_zsmul_eq_zero O h hG 1
  have hMax2 := fun v => (single_lift_shift_growth_and_image h hG hq 1 v).1
  have my := fun v hWitness => eventualEquality_zero_weights h hG 1 (hy v hWitness)
  have hBox2 := fun v hWitness => (hMax2 v).box h hG (my v hWitness)
  have hFirstEstimate2 := fun v => weighted_form_orthogonal_to_pair O h hG 1 hq.weight3 (generator_pencil_ne_zero (1 : LinearGroup p j) v)
  have equivC := fun v hWitness => graph_orthogonal_of_avoids_level O h hG (hy v hWitness)
  obtain ⟨mem, saturated_of_lift_base⟩ := interpolated_shift_mem_and_image h hG hq 1 C s
  have mem' := EventuallyMatchesGrowth.mem_growth_matching_closure (EventuallyMatchesGrowth.eval2 h hG C my s)
  have label : ∀ v ∈ C, O.inducedMap (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      O.Z.F γ (generatorPencil (1 : LinearGroup p j) v) ⊞₂ O.inducedMap (y v) ⊞₂ ϱ • V' O 1 := fun v hWitness => by
    rw [GrowthActionCompatibility.inducedMap, (map_preserves_cone_geometry h hG O.T (EventuallyMatchesGrowth.mem_growth_matching_closure (hMax2 v)) (EventuallyMatchesGrowth.mem_growth_matching_closure (my v hWitness))).2.1, box_comm,
      box_comm (O.Z.F γ _), T.box_assoc2 (equivC v hWitness) (hFirstEstimate2 v)]
    exact congrArg _ (single_lift_shift_growth_and_image h hG hq 1 v).2
  refine dist_eq_zero.1 ((map_preserves_cone_geometry h hG O.T (EventuallyMatchesGrowth.mem_growth_matching_closure (EventuallyMatchesGrowth.eval2 h hG C hBox2 s))
    ((isSubcone_and_isClosed h hG 1).1.box _ mem _ mem')).1.symm.trans (dist_eq_zero.2 ?_))
  rw [map_projective_evaluation h hG O.T C hBox2 s, projective_op_congr C s label, T.projective_op_pair_shift (fun v hWitness => T.orthogonal_to_both_box (hFirstEstimate2 v) (equivC v hWitness)),
    (O.Z.projective_box_split_orthogonal (generator_forms_independent 1) hq.weight3 C _ (fun v hWitness => O.cancelled_graph_of_avoids_level h hG (hy v hWitness)) s).1,
    (map_preserves_cone_geometry h hG O.T mem mem').2.1, map_projective_evaluation h hG O.T C my s, box_comm (O.T.inducedMap.toFiltration3 (fibreInterp p C _ s)),
    box_comm (fibreInterp p C _ s),
    T.box_assoc2 (T.orthogonal_to_both_projective_op equivC s) (rat_indicator_orthogonal_to_pair h hG hq.weight3 1 C s)]
  exact congrArg _ saturated_of_lift_base.symm
private theorem norm_sq_of_orthogonal_graph_split {g : LinearGroup p j} {u : W.M.F} (mem : u ∈ growthMatchingClosure G g) {x : O.T.N.F} {c : ℝ≥0}
    (e : O.inducedMap u = x ⊞₂ c • V' O g) (hx : IsFiberStable O g x) (trace_zero_on_real_span : ∀ i, reduceCoeffs (survives g i) ≠ 0 → pairing2 x (O.G' (survives g i)) = 0) :
    norm2 u ^ 2 = 2 * c ^ 2 * (j * dyadicScale η) + norm2 x ^ 2 := by
  rw [← inner_self, ← (map_preserves_cone_geometry h hG O.T mem mem).2.2, inner_self, ← GrowthActionCompatibility.inducedMap, e, normOf_box_sq, inner_smul_right2,
    (eq_zero_of_zsmul_eq_zero O h hG g).vectorJet_gram_V_and_orthogonal hx.1, trace_zero_on_real_span 0 ((generator_forms_independent g).ne_zero 0), trace_zero_on_real_span 1 ((generator_forms_independent g).ne_zero 1), normOf_smul, mul_pow,
    pair_sum_norm_sq O h hG]
  ring
private theorem gram_weighted_form_growth_zero (hγ : isAdmissibleWeight p γ) {d : CoordSpace p} (hd : d ≠ 0) {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) :
    pairing2 (O.Z.F γ d) (O.G' a) = 0 := (inner_comm _ _).trans (((O.cancelled_growth_of_reduce_ne_zero h hG ha).weight3 hγ).1 _ hd)
theorem scaled_shift_norm_sq (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (s) :
    norm2 (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 = 2 * ϱ ^ 2 * (j * dyadicScale η) + norm2 (O.Z.F γ (generatorPencil g s)) ^ 2 :=
  norm_sq_of_orthogonal_graph_split h hG (EventuallyMatchesGrowth.mem_growth_matching_closure (single_lift_shift_growth_and_image h hG hq g s).1) (single_lift_shift_growth_and_image h hG hq g s).2
    (weighted_form_orthogonal_to_pair O h hG g hq.weight3 (generator_pencil_ne_zero g s)) fun _ => gram_weighted_form_growth_zero h hG hq.weight3 (generator_pencil_ne_zero g s)
theorem interpolated_shift_norm_sq (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    norm2 (fibreInterp p C (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * dyadicScale η) + norm2 (ratIndicator O γ g C s) ^ 2 := by
  obtain ⟨mem, saturated_of_lift_base⟩ := interpolated_shift_mem_and_image h hG hq g C s
  exact_mod_cast norm_sq_of_orthogonal_graph_split h hG mem saturated_of_lift_base (rat_indicator_orthogonal_to_pair h hG hq.weight3 g C s) fun i hi =>
    gram_projective_op_eq_zero (O.adapted_growth_cancellation_and_gram h hG g i).1 (fun v _ => ⟨gram_weighted_form_growth_zero h hG hq.weight3 (generator_pencil_ne_zero g v) hi,
      (inner_comm _ _).trans (O.lowElement_cancels_and_orthogonal h hG hq.weight3 g i (generator_pencil_ne_zero g v)).2⟩) s
theorem interpolated_shift_dist_eq (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (fibreInterp p C (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (ratIndicator O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (generatorPencil g s)) := by
  obtain ⟨mem, saturated_of_lift_base⟩ := interpolated_shift_mem_and_image h hG hq g C s
  obtain ⟨mem', label⟩ := single_lift_shift_growth_and_image h hG hq g s
  rw [← (map_preserves_cone_geometry h hG O.T mem (EventuallyMatchesGrowth.mem_growth_matching_closure (mem'.smul h hG _))).1, O.T.transfer_smul2, ← GrowthActionCompatibility.inducedMap, ← GrowthActionCompatibility.inducedMap, saturated_of_lift_base, label,
    smul_box _ (O.Z.F γ _), smul_smul, ← O.Z.F_smul_weight hq.weight3 _ (generator_pencil_ne_zero g s)]
  exact (eq_zero_of_zsmul_eq_zero O h hG g).dist_box_eq_of_compatible (rat_indicator_orthogonal_to_pair h hG hq.weight3 g C s)
    (weighted_form_orthogonal_to_pair O h hG g (hq.weight3.smul _) (generator_pencil_ne_zero g s)) _

end AuxiliaryTheory.PrimeCoordinates.ProjectiveLifts
