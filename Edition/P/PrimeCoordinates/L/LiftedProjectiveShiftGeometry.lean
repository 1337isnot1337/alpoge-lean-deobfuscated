/- Reading edition
Under W.IsDense, WindowParams p η l, and Good D η l j G, computes O.inducedMap and
squared norms of scaledShiftFamily and its fibreInterp, splits fibreInterp over
AvoidsLevelCoordinates terms, and reduces distance to O.Z.F on generatorPencil.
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
abbrev generatorPencil (g : LinearGroup p j) (s : OnePoint (ZMod p)) : CoordSpace p := pencilLine p (reduceCoeffs (basisImage g 0)) (reduceCoeffs (basisImage g 1)) s
abbrev scaledShiftFamily (q y : LevelFunction W (j + 1)) (g : LinearGroup p j) : OnePoint (ZMod p) → W.M.F := projectivePairSum q y (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1))
theorem generator_pencil_ne_zero (g : LinearGroup p j) (s) : generatorPencil g s ≠ 0 := pencil_line_ne_zero (generator_forms_independent g) s
theorem EventuallyMatchesGrowth.mem_growth_matching_closure {g : LinearGroup p j} {β} {u : W.M.F} (hu : EventuallyMatchesGrowth G g β u) : u ∈ growthMatchingClosure G g := subset_closure ⟨β, hu⟩

variable [W.IsDense] (O : GrowthActionCompatibility D η l G) (h : WindowParams p η l) (hG : Good D η l j G)
abbrev V' (g : LinearGroup p j) : O.T.N.F := O.G' (basisImage g 0) ⊞₂ O.G' (basisImage g 1)
abbrev IsOrthogonalToPair (g : LinearGroup p j) : O.T.N.F → Prop := OrthogonalToBoth (O.G' (basisImage g 0)) (O.lowerSumExcept g 0) (O.G' (basisImage g 1)) (O.lowerSumExcept g 1)
include h hG
theorem up_successor_equivariant : Eqv (G.up (j + 1)) := (hG.up_properties h j.le_succ).1.eqv
theorem compatibleOppositePairs_of_growth (g : LinearGroup p j) : CompatibleOppositePairs (O.G' (basisImage g 0)) (O.lowerSumExcept g 0) (O.G' (basisImage g 1)) (O.lowerSumExcept g 1) :=
  ⟨(O.adapted_growth_cancellation_and_gram h hG g 0).1, (O.adapted_growth_cancellation_and_gram h hG g 1).1,
    ((O.adapted_growth_cancellation_and_gram h hG g 0).1.compatible_iff_inner_add_eq_zero _).1 ((O.adapted_growth_cancellation_and_gram h hG g 0).2 _ (coordinateExpansion_zero_isAdapted_of_eqv (up_successor_equivariant h hG) g)).1⟩
theorem weighted_form_orthogonal_to_pair (g : LinearGroup p j) {γ} (hγ : isAdmissibleWeight p γ) {d : CoordSpace p} (hd : d ≠ 0) : IsOrthogonalToPair O g (O.Z.F γ d) :=
  ⟨((O.adapted_growth_cancellation_and_gram h hG g 0).1.compatible_iff_inner_add_eq_zero _).1 (O.lowElement_cancels_and_orthogonal h hG hγ g 0 hd).1,
    ((O.adapted_growth_cancellation_and_gram h hG g 1).1.compatible_iff_inner_add_eq_zero _).1 (O.lowElement_cancels_and_orthogonal h hG hγ g 1 hd).1⟩
theorem graph_orthogonal_of_avoids_level {y : W.M.F} (hy : AvoidsLevelCoordinates p j y) : IsOrthogonalToPair O 1 (O.inducedMap y) :=
  ⟨((O.adapted_growth_cancellation_and_gram h hG 1 0).1.compatible_iff_inner_add_eq_zero _).1 ((O.adapted_growth_cancellation_and_gram h hG 1 0).2 _ (AvoidsLevelCoordinates.coordinateExpansion_isAdapted hy 0)).1,
    ((O.adapted_growth_cancellation_and_gram h hG 1 1).1.compatible_iff_inner_add_eq_zero _).1 ((O.adapted_growth_cancellation_and_gram h hG 1 1).2 _ (AvoidsLevelCoordinates.coordinateExpansion_isAdapted hy 1)).1⟩
theorem lift_smul_up_zero (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.lift_up_zero h hG).smul h hG ϱ
private theorem pair_sum_eq_graph_growth_sum (g : LinearGroup p j) : V' O g = O.inducedMap (transformedGrowthSum G g {0, 1}) := by
  rw [transformedGrowthSum, finsetBoxSum_pair]
  exact (map_preserves_cone_geometry h hG O.T (EventuallyMatchesGrowth.mem_growth_matching_closure ((O.lift_up_zero h hG).single_coordinate_condition h hG g 0))
    (EventuallyMatchesGrowth.mem_growth_matching_closure ((O.lift_up_zero h hG).single_coordinate_condition h hG g 1))).2.1.symm
theorem pair_sum_norm_sq (g : LinearGroup p j) : norm2 (V' O g) ^ 2 = 2 * (j * windowLogWidth η) := by
  have one : ∀ i, norm2 (O.G' (basisImage g i)) ^ 2 = j * windowLogWidth η := fun i => by
    have mem := EventuallyMatchesGrowth.mem_growth_matching_closure ((O.lift_up_zero h hG).single_coordinate_condition h hG g i)
    rw [← inner_self, (map_preserves_cone_geometry h hG O.T mem mem).2.2, (O.lift_up_zero h hG).gramUp _ (nondegenerate_lifted_coord g i), NNReal.coe_one, one_mul]
  rw [normOf_box_sq, one, one, ((O.adapted_growth_cancellation_and_gram h hG g 0).2 _ (coordinateExpansion_zero_isAdapted_of_eqv (up_successor_equivariant h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : LevelFunction W (j + 1)}
theorem lifted_shift_growth_and_image (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (g : LinearGroup p j) (s) : EventuallyMatchesGrowth G g (twoCoordinateWeight ϱ) (scaledShiftFamily q q' g s) ∧
    O.inducedMap (scaledShiftFamily q q' g s) = O.Z.F γ (generatorPencil g s) ⊞₂ O.Z.F γ' (generatorPencil g (companionPoint s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', f⟩ := exists_projective_generator_change g s
  have m := hq.single_coordinate_condition h hG g' 0
  have m' := hq'.single_coordinate_condition h hG g' 1
  have ind := generator_forms_independent g'
  rw [scaledShiftFamily, projectivePairSum, ← f.line, ← f.second_line]
  refine ⟨(m.box h hG m').congr h hG (weightedSum_eq_of_span_eq h hG g' g _ _ f.span ϱ _ _ (two_coordinate_weight_apply ϱ) (two_coordinate_weight_apply ϱ)), ?_⟩
  rw [GrowthActionCompatibility.inducedMap, (map_preserves_cone_geometry h hG O.T (EventuallyMatchesGrowth.mem_growth_matching_closure m) (EventuallyMatchesGrowth.mem_growth_matching_closure m')).2.1]
  refine (congrArg₂ _ (hq.map_eval_of_reduction_ne_zero h hG (ind.ne_zero 0)) (hq'.map_eval_of_reduction_ne_zero h hG (ind.ne_zero 1))).trans ?_
  refine ((compatibleOppositePairs_of_growth O h hG g').box_translation_interchange (weighted_form_orthogonal_to_pair O h hG g' hq.admissible_weight (ind.ne_zero 0))
    (weighted_form_orthogonal_to_pair O h hG g' hq'.admissible_weight (ind.ne_zero 1)) ϱ).trans ?_
  rw [pair_sum_eq_graph_growth_sum O h hG, ← generatorSum_eq_of_span_eq h hG g' g _ _ f.span, ← pair_sum_eq_graph_growth_sum O h hG, generatorPencil, generatorPencil, ← f.first_reduction, ← f.second_reduction]
  rfl
theorem single_lift_shift_growth_and_image (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (s) :
    EventuallyMatchesGrowth G g (twoCoordinateWeight ϱ) (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.inducedMap (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (generatorPencil g s) ⊞₂ ϱ • V' O g := by
  simpa only [F_zero_weight _ (generator_pencil_ne_zero g _), box_zero] using lifted_shift_growth_and_image h hG hq (lift_smul_up_zero O h hG ϱ) g s
abbrev interpolatedWeightedPencil (O : GrowthActionCompatibility D η l G) (γ : ℝ → ℝ≥0) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := fibreInterp p C fun v => O.Z.F γ (generatorPencil g v)
theorem interpolated_weighted_pencil_orthogonal_to_pair (hγ : isAdmissibleWeight p γ) (g : LinearGroup p j) (C) (s) : IsOrthogonalToPair O g (interpolatedWeightedPencil O γ g C s) :=
  (compatibleOppositePairs_of_growth O h hG g).orthogonal_to_both_projective_op (fun v _ => weighted_form_orthogonal_to_pair O h hG g hγ (generator_pencil_ne_zero g v)) s
theorem interpolated_shift_mem_and_image (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    fibreInterp p C (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g) s ∈ growthMatchingClosure G g ∧
    O.inducedMap (fibreInterp p C (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g) s) =
      interpolatedWeightedPencil O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (single_lift_shift_growth_and_image h hG hq g v).1
  refine ⟨EventuallyMatchesGrowth.mem_growth_matching_closure (EventuallyMatchesGrowth.eval2 h hG C mem s), (map_projective_evaluation h hG O.T C mem s).trans ?_⟩
  rw [projective_op_congr C s fun v _ => (single_lift_shift_growth_and_image h hG hq g v).2]
  exact (compatibleOppositePairs_of_growth O h hG g).projective_op_pair_shift (fun v _ => weighted_form_orthogonal_to_pair O h hG g hq.admissible_weight (generator_pencil_ne_zero g v)) ϱ s
theorem split (hq : O.Lift ϱ γ q) (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, AvoidsLevelCoordinates p j (y v)) (s) :
    fibreInterp p C (fun v => scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      fibreInterp p C (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ fibreInterp p C y s := by
  have T := compatibleOppositePairs_of_growth O h hG 1
  have hAtOne := fun v => (single_lift_shift_growth_and_image h hG hq 1 v).1
  have my := fun v hWitness => eventualEquality_zero_weights h hG 1 (hy v hWitness)
  have hBoxAtV := fun v hWitness => (hAtOne v).box h hG (my v hWitness)
  have hFormOrtho := fun v => weighted_form_orthogonal_to_pair O h hG 1 hq.admissible_weight (generator_pencil_ne_zero (1 : LinearGroup p j) v)
  have hYOrtho := fun v hWitness => graph_orthogonal_of_avoids_level O h hG (hy v hWitness)
  obtain ⟨mem, hInterpImg⟩ := interpolated_shift_mem_and_image h hG hq 1 C s
  have mem' := EventuallyMatchesGrowth.mem_growth_matching_closure (EventuallyMatchesGrowth.eval2 h hG C my s)
  have label : ∀ v ∈ C, O.inducedMap (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      O.Z.F γ (generatorPencil (1 : LinearGroup p j) v) ⊞₂ O.inducedMap (y v) ⊞₂ ϱ • V' O 1 := fun v hWitness => by
    rw [GrowthActionCompatibility.inducedMap, (map_preserves_cone_geometry h hG O.T (EventuallyMatchesGrowth.mem_growth_matching_closure (hAtOne v)) (EventuallyMatchesGrowth.mem_growth_matching_closure (my v hWitness))).2.1, box_comm,
      box_comm (O.Z.F γ _), T.box_assoc2 (hYOrtho v hWitness) (hFormOrtho v)]
    exact congrArg _ (single_lift_shift_growth_and_image h hG hq 1 v).2
  refine dist_eq_zero.1 ((map_preserves_cone_geometry h hG O.T (EventuallyMatchesGrowth.mem_growth_matching_closure (EventuallyMatchesGrowth.eval2 h hG C hBoxAtV s))
    ((isSubcone_and_isClosed h hG 1).1.box _ mem _ mem')).1.symm.trans (dist_eq_zero.2 ?_))
  rw [map_projective_evaluation h hG O.T C hBoxAtV s, projective_op_congr C s label, T.projective_op_pair_shift (fun v hWitness => T.orthogonal_to_both_box (hFormOrtho v) (hYOrtho v hWitness)),
    (O.Z.projective_box_split_orthogonal (generator_forms_independent 1) hq.admissible_weight C _ (fun v hWitness => O.cancelled_graph_of_avoids_level h hG (hy v hWitness)) s).1,
    (map_preserves_cone_geometry h hG O.T mem mem').2.1, map_projective_evaluation h hG O.T C my s, box_comm (O.T.inducedMap.toFiltration3 (fibreInterp p C _ s)),
    box_comm (fibreInterp p C _ s),
    T.box_assoc2 (T.orthogonal_to_both_projective_op hYOrtho s) (interpolated_weighted_pencil_orthogonal_to_pair h hG hq.admissible_weight 1 C s)]
  exact congrArg _ hInterpImg.symm
private theorem norm_sq_of_orthogonal_graph_split {g : LinearGroup p j} {u : W.M.F} (mem : u ∈ growthMatchingClosure G g) {x : O.T.N.F} {c : ℝ≥0}
    (e : O.inducedMap u = x ⊞₂ c • V' O g) (hx : IsOrthogonalToPair O g x) (hPairZero : ∀ i, reduceCoeffs (basisImage g i) ≠ 0 → pairing2 x (O.G' (basisImage g i)) = 0) :
    norm2 u ^ 2 = 2 * c ^ 2 * (j * windowLogWidth η) + norm2 x ^ 2 := by
  rw [← inner_self, ← (map_preserves_cone_geometry h hG O.T mem mem).2.2, inner_self, ← GrowthActionCompatibility.inducedMap, e, normOf_box_sq, inner_smul_right2,
    (compatibleOppositePairs_of_growth O h hG g).pairing_box_right hx.1, hPairZero 0 ((generator_forms_independent g).ne_zero 0), hPairZero 1 ((generator_forms_independent g).ne_zero 1), normOf_smul, mul_pow,
    pair_sum_norm_sq O h hG]
  ring
private theorem gram_weighted_form_growth_zero (hγ : isAdmissibleWeight p γ) {d : CoordSpace p} (hd : d ≠ 0) {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) :
    pairing2 (O.Z.F γ d) (O.G' a) = 0 := (inner_comm _ _).trans (((O.cancelled_growth_of_reduce_ne_zero h hG ha).pairings_eq_zero_and_cancels hγ).1 _ hd)
theorem scaled_shift_norm_sq (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (s) :
    norm2 (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 = 2 * ϱ ^ 2 * (j * windowLogWidth η) + norm2 (O.Z.F γ (generatorPencil g s)) ^ 2 :=
  norm_sq_of_orthogonal_graph_split h hG (EventuallyMatchesGrowth.mem_growth_matching_closure (single_lift_shift_growth_and_image h hG hq g s).1) (single_lift_shift_growth_and_image h hG hq g s).2
    (weighted_form_orthogonal_to_pair O h hG g hq.admissible_weight (generator_pencil_ne_zero g s)) fun _ => gram_weighted_form_growth_zero h hG hq.admissible_weight (generator_pencil_ne_zero g s)
theorem interpolated_shift_norm_sq (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    norm2 (fibreInterp p C (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * windowLogWidth η) + norm2 (interpolatedWeightedPencil O γ g C s) ^ 2 := by
  obtain ⟨mem, hInterpImg⟩ := interpolated_shift_mem_and_image h hG hq g C s
  exact_mod_cast norm_sq_of_orthogonal_graph_split h hG mem hInterpImg (interpolated_weighted_pencil_orthogonal_to_pair h hG hq.admissible_weight g C s) fun i hi =>
    gram_projective_op_eq_zero (O.adapted_growth_cancellation_and_gram h hG g i).1 (fun v _ => ⟨gram_weighted_form_growth_zero h hG hq.admissible_weight (generator_pencil_ne_zero g v) hi,
      (inner_comm _ _).trans (O.lowElement_cancels_and_orthogonal h hG hq.admissible_weight g i (generator_pencil_ne_zero g v)).2⟩) s
theorem interpolated_shift_dist_eq (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (fibreInterp p C (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (interpolatedWeightedPencil O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (generatorPencil g s)) := by
  obtain ⟨mem, hInterpImg⟩ := interpolated_shift_mem_and_image h hG hq g C s
  obtain ⟨mem', label⟩ := single_lift_shift_growth_and_image h hG hq g s
  rw [← (map_preserves_cone_geometry h hG O.T mem (EventuallyMatchesGrowth.mem_growth_matching_closure (mem'.smul h hG _))).1, O.T.transfer_smul2, ← GrowthActionCompatibility.inducedMap, ← GrowthActionCompatibility.inducedMap, hInterpImg, label,
    smul_box _ (O.Z.F γ _), smul_smul, ← O.Z.F_smul_weight hq.admissible_weight _ (generator_pencil_ne_zero g s)]
  exact (compatibleOppositePairs_of_growth O h hG g).dist_box_eq_of_orthogonalToBoth (interpolated_weighted_pencil_orthogonal_to_pair h hG hq.admissible_weight g C s)
    (weighted_form_orthogonal_to_pair O h hG g (hq.admissible_weight.smul _) (generator_pencil_ne_zero g s)) _

end AuxiliaryTheory.PrimeCoordinates.ProjectiveLifts
