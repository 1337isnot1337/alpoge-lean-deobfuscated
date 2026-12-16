/- Reading edition
Defines generator pencils and shifted families attached to auxiliary generators with
two-coordinate weights. Proves nonvanishing, fibre stability, orthogonality to generators,
and formulas for norms, images, and distances of fibre interpolations.
-/

module

public import P.SpecialSubvarieties.S.SingleModuleReexportF
public import P.PrimeCoordinates.F.FibreInterpolationOrthogonalPairsPart2
public import P.PrimeCoordinates.G.GeneratorPencilsAndCoordinateReductionPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveGram

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

theorem finsetBoxSum_pair {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (u : ℕ → X) :
    coneSum ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  rw [show coneSum ({0, 1} : Finset ℕ) u =
      coneSum {0, 1} fun i => if i ∈ ({0, 1} : Finset ℕ) then u i else 0 by
    unfold coneSum; congr 1; exact List.map_congr_left fun i hi => by simp [Finset.mem_toList.1 hi],
    LinearCombinations.boxSum_eq_box_of_support_pair (by decide) subset_rfl fun i hi => by simp [hi]]
  simp

abbrev twoCoordinateWeight (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)

abbrev generatorPencil (g : LinearGroup p j) (s : OnePoint (ZMod p)) : CoordSpace p := pencilLine p (reduceCoeffs (survives g 0)) (reduceCoeffs (survives g 1)) s

abbrev scaledShiftFamily (q y : LevelFunction W (j + 1)) (g : LinearGroup p j) : OnePoint (ZMod p) → W.M.F :=
  component2 q y (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1))

theorem generator_pencil_ne_zero (g : LinearGroup p j) (s) : generatorPencil g s ≠ 0 := pencil_line_ne_zero (generator_forms_independent g) s

theorem EventuallyMatchesGrowth.mem_growth_matching_closure {g : LinearGroup p j} {β} {u : W.M.F} (hu : EventuallyMatchesGrowth G g β u) : u ∈ growthMatchingClosure G g :=
  AuxiliaryTheory.PrimeCoordinates.EventuallyMatchesGrowth.mem_hom_iff_intertwines hu

variable [W.IsDense] (O : GrowthActionCompatibility D η l G) (h : WindowParameterBounds p η l) (hG : Good D η l j G)

abbrev V' (g : LinearGroup p j) : O.T.N.F := O.G' (survives g 0) ⊞₂ O.G' (survives g 1)

abbrev IsFiberStable (g : LinearGroup p j) : O.T.N.F → Prop :=
  OrthogonalToBoth (O.G' (survives g 0)) (O.lowerSumExcept g 0) (O.G' (survives g 1)) (O.lowerSumExcept g 1)

include h hG

theorem up_successor_equivariant : Eqv (G.up (j + 1)) := (Good.up_properties h hG (n := j + 1) (Nat.le_succ j)).1.eqv

theorem eq_zero_of_zsmul_eq_zero (g : LinearGroup p j) : ExplicitAbc (O.G' (survives g 0)) (O.lowerSumExcept g 0) (O.G' (survives g 1)) (O.lowerSumExcept g 1) :=
  ⟨O.opposite_growth_lower_sum_except h hG g 0, O.opposite_growth_lower_sum_except h hG g 1,
    (O.opposite_growth_lower_sum_except h hG g 0).compatible_iff_params_ok.1 ((O.adapted_growth_cancellation_and_gram h hG g 0).2 _ (isAdapted_of_fixed_other_indices (up_successor_equivariant h hG) g)).1⟩

theorem weighted_form_orthogonal_to_pair (g : LinearGroup p j) {γ} (hγ : isAdmissibleWeight p γ) {d : CoordSpace p} (hd : d ≠ 0) :
    IsFiberStable O g (O.Z.F γ d) :=
  ⟨(O.opposite_growth_lower_sum_except h hG g 0).compatible_iff_params_ok.1 (O.lowElement_cancels_and_orthogonal h hG hγ g 0 hd).1,
    (O.opposite_growth_lower_sum_except h hG g 1).compatible_iff_params_ok.1 (O.lowElement_cancels_and_orthogonal h hG hγ g 1 hd).1⟩

theorem orthogonality_of_coordinate_separation {y : W.M.F} (hy : AvoidsLevelCoordinates p j y) : IsFiberStable O 1 (O.inducedMap y) :=
  ⟨(O.opposite_growth_lower_sum_except h hG 1 0).compatible_iff_params_ok.1 ((O.adapted_growth_cancellation_and_gram h hG 1 0).2 y (AvoidsLevelCoordinates.agreeOff hy 0)).1,
    (O.opposite_growth_lower_sum_except h hG 1 1).compatible_iff_params_ok.1 ((O.adapted_growth_cancellation_and_gram h hG 1 1).2 y (AvoidsLevelCoordinates.agreeOff hy 1)).1⟩

theorem lift_smul_up_zero (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := O.lift_smul_up_zero h hG ϱ

theorem pair_sum_norm_sq (g : LinearGroup p j) : norm2 (V' O g) ^ 2 = 2 * (j * dyadicScale η) := by
  rw [V', MetricCone.normOf_box_sq, ← MetricCone.inner_self, ← MetricCone.inner_self, O.gram_generator_self h hG g 0, O.gram_generator_self h hG g 1]
  change _ + 2 * pairing2 (O.G' (survives g 0)) (O.inducedMap _) = _
  rw [((O.adapted_growth_cancellation_and_gram h hG g 0).2 _ (isAdapted_of_fixed_other_indices (up_successor_equivariant h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : LevelFunction W (j + 1)}

abbrev ratIndicator (O : GrowthActionCompatibility D η l G) (γ : ℝ → ℝ≥0) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := fibreInterp p C fun v => O.Z.F γ (generatorPencil g v)

theorem rat_indicator_orthogonal_to_pair (hγ : isAdmissibleWeight p γ) (g : LinearGroup p j) (C) (s) : IsFiberStable O g (ratIndicator O γ g C s) :=
  (eq_zero_of_zsmul_eq_zero O h hG g).orthogonal_to_both_projective_op (fun v _ => weighted_form_orthogonal_to_pair O h hG g hγ (generator_pencil_ne_zero g v)) s

private theorem norm_sq_box_smul_pencil_sum (g : LinearGroup p j) {x : O.T.N.F} (hx : IsFiberStable O g x)
    (hi : ∀ i, pairing2 x (O.G' (survives g i)) = 0) (c : ℝ≥0) :
    norm2 (x ⊞₂ c • V' O g) ^ 2 = 2 * c ^ 2 * (j * dyadicScale η) + norm2 x ^ 2 := by
  rw [MetricCone.normOf_box_sq, normOf_smul, mul_pow, pair_sum_norm_sq O h hG g, inner_smul_right2,
    (eq_zero_of_zsmul_eq_zero O h hG g).vectorJet_gram_V_and_orthogonal hx.1, hi 0, hi 1]
  ring

variable (hq : O.Lift ϱ γ q)
include hq

private theorem gram_partition_pencil_generator_eq_zero (g : LinearGroup p j) (i : ℕ) (s) : pairing2 (O.Z.F γ (generatorPencil g s)) (O.G' (survives g i)) = 0 := by
  have k := O.lowElement_cancels_and_orthogonal h hG hq.weight3 g i (generator_pencil_ne_zero g s)
  have e : pairing2 _ (O.G' (survives g i)) + pairing2 _ (O.lowerSumExcept g i) = 0 := (O.opposite_growth_lower_sum_except h hG g i).compatible_iff_params_ok.1 k.1
  rw [inner_comm _ (O.lowerSumExcept g i), k.2] at e; linarith

theorem matches_growth_and_graph_of_lift (hq' : O.Lift ϱ γ' q') (g : LinearGroup p j) (s) :
    EventuallyMatchesGrowth G g (twoCoordinateWeight ϱ) (scaledShiftFamily q q' g s) ∧
    O.inducedMap (scaledShiftFamily q q' g s) = O.Z.F γ (generatorPencil g s) ⊞₂ O.Z.F γ' (generatorPencil g (companionPoint s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', hg'⟩ := exists_projective_generator_change g s
  have hEval : scaledShiftFamily q q' g s = q (evenLinearForm (survives g' 0)) ⊞₂ q' (evenLinearForm (survives g' 1)) := by
    simp only [scaledShiftFamily, component2, hg'.line, hg'.evenForm_eq]
  have hd₀ : reduceCoeffs (survives g' 0) ≠ 0 := hg'.coeff_zero_eq3 ▸ generator_pencil_ne_zero g s
  have hd₁ : reduceCoeffs (survives g' 1) ≠ 0 := hg'.coeff_one_eq ▸ generator_pencil_ne_zero g (companionPoint s)
  have hUZero := hq.single_coordinate_condition h hG g' 0
  have hu₁ := hq'.single_coordinate_condition h hG g' 1
  have hw : ∀ i, twoCoordinateWeight ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  refine ⟨hEval ▸ AuxiliaryTheory.PrimeCoordinates.EventuallyMatchesGrowth.congr h hG (AuxiliaryTheory.PrimeCoordinates.EventuallyMatchesGrowth.box h hG hUZero hu₁)
    (weightedSum_eq_of_span_eq h hG g' g {0, 1} {0, 1} hg'.span ϱ _ _ hw hw), ?_⟩
  rw [hEval, O.graphSubgroup_box h hG hUZero.mem_hom_iff_intertwines hu₁.mem_hom_iff_intertwines, hq.map_eval_of_reduction_ne_zero h hG hd₀, hq'.map_eval_of_reduction_ne_zero h hG hd₁,
    (eq_zero_of_zsmul_eq_zero O h hG g').box_translation_interchange (weighted_form_orthogonal_to_pair O h hG g' hq.weight3 hd₀) (weighted_form_orthogonal_to_pair O h hG g' hq'.weight3 hd₁),
    hg'.coeff_zero_eq3, hg'.coeff_one_eq]
  congr 2
  simp only [V']
  rw [← O.graphSubgroup_box h hG (GrowthActionCompatibility.up_matchesGrowth_single h hG g' 0).mem_hom_iff_intertwines (GrowthActionCompatibility.up_matchesGrowth_single h hG g' 1).mem_hom_iff_intertwines,
    ← O.graphSubgroup_box h hG (GrowthActionCompatibility.up_matchesGrowth_single h hG g 0).mem_hom_iff_intertwines (GrowthActionCompatibility.up_matchesGrowth_single h hG g 1).mem_hom_iff_intertwines,
    hg'.line, hg'.evenForm_eq]
  have key := Le.shift_nsmul (up_successor_equivariant h hG) (up_successor_equivariant h hG)
    (Good.up_properties h hG (n := j + 1) (Nat.le_succ j)).2.1
  induction s using OnePoint.rec with
  | infty => simp only [projectiveForm, projectiveCompanion]; rw [box_comm]
  | coe s =>
    simp only [projectiveForm, projectiveCompanion]
    simpa only [nsmul_eq_mul] using congrArg O.inducedMap (key s.val (nondegenerate_transformed_pair g))

theorem matches_growth_and_graph_smul_up (g : LinearGroup p j) (s) :
    EventuallyMatchesGrowth G g (twoCoordinateWeight ϱ) (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.inducedMap (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (generatorPencil g s) ⊞₂ ϱ • V' O g := by
  have key := matches_growth_and_graph_of_lift h hG hq (O.lift_smul_up_zero h hG ϱ) g s
  rwa [embed_base_eq_zero O.Z (generator_pencil_ne_zero g _), box_zero] at key

theorem fibre_interp_mem_and_graph_eq (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    fibreInterp p C (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g) s ∈ growthMatchingClosure G g ∧
    O.inducedMap (fibreInterp p C (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g) s) =
      ratIndicator O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (matches_growth_and_graph_smul_up h hG hq g v).1
  refine ⟨(AuxiliaryTheory.PrimeCoordinates.EventuallyMatchesGrowth.eval2 h hG C mem s).mem_hom_iff_intertwines, ?_⟩
  show O.T.inducedMap.toFiltration3 (fibreInterp p C _ s) = _
  rw [map_projective_evaluation h hG O.T C mem s, projective_op_congr C s (fun v _ => (matches_growth_and_graph_smul_up h hG hq g v).2)]
  exact (eq_zero_of_zsmul_eq_zero O h hG g).projective_op_pair_shift (fun v _ => weighted_form_orthogonal_to_pair O h hG g hq.weight3 (generator_pencil_ne_zero g v)) _ s

theorem split (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, AvoidsLevelCoordinates p j (y v)) (s) :
    fibreInterp p C (fun v => scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      fibreInterp p C (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ fibreInterp p C y s := by
  have T := eq_zero_of_zsmul_eq_zero O h hG 1
  have hOneAux := fun v => weighted_form_orthogonal_to_pair O h hG 1 hq.weight3 (generator_pencil_ne_zero (1 : LinearGroup p j) v)
  have hVAux := fun v hWitness => orthogonality_of_coordinate_separation O h hG (hy v hWitness)
  have hBoxMem := fun v (_ : v ∈ C) => (matches_growth_and_graph_smul_up h hG hq 1 v).1
  have my := fun v hWitness => eventualEquality_zero_weights h hG 1 (hy v hWitness)
  have hBox := fun v hWitness => EventuallyMatchesGrowth.box h hG (hBoxMem v hWitness) (my v hWitness)
  have e : ∀ v ∈ C, O.inducedMap (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      (O.Z.F γ (generatorPencil 1 v) ⊞₂ O.inducedMap (y v)) ⊞₂ ϱ • V' O 1 := fun v hWitness => by
    rw [O.graphSubgroup_box h hG (hBoxMem v hWitness).mem_hom_iff_intertwines (my v hWitness).mem_hom_iff_intertwines, (matches_growth_and_graph_smul_up h hG hq 1 v).2,
      box_comm _ (O.inducedMap (y v)), ← T.box_assoc2 (hVAux v hWitness) (hOneAux v), box_comm (O.inducedMap (y v))]
  have fx := EventuallyMatchesGrowth.eval2 h hG C hBoxMem s
  have hFiber := EventuallyMatchesGrowth.eval2 h hG C my s
  refine O.graphSubgroup_injective h hG (EventuallyMatchesGrowth.eval2 h hG C hBox s).mem_hom_iff_intertwines (EventuallyMatchesGrowth.box h hG fx hFiber).mem_hom_iff_intertwines ?_
  rw [O.graphSubgroup_box h hG fx.mem_hom_iff_intertwines hFiber.mem_hom_iff_intertwines, (fibre_interp_mem_and_graph_eq h hG hq 1 C s).2]
  change O.T.inducedMap.toFiltration3 _ = _ ⊞₂ O.T.inducedMap.toFiltration3 _
  rw [map_projective_evaluation h hG O.T C hBox s, map_projective_evaluation h hG O.T C my s, projective_op_congr C s e]
  show _ = _ ⊞₂ fibreInterp p C (fun v => O.inducedMap (y v)) s
  rw [T.projective_op_pair_shift (z := fun v => O.Z.F γ (generatorPencil 1 v) ⊞₂ O.inducedMap (y v))
      (fun v hWitness => T.orthogonal_to_both_box (hOneAux v) (hVAux v hWitness)),
    (O.Z.projective_box_split_orthogonal (generator_forms_independent 1) hq.weight3 C _ (fun v hWitness => O.cancelled_graph_of_avoids_level h hG (hy v hWitness)) s).1]
  exact ((congrArg (· ⊞₂ _) (box_comm _ _)).trans
    (T.box_assoc2 (T.orthogonal_to_both_projective_op hVAux s) (rat_indicator_orthogonal_to_pair h hG hq.weight3 1 C s) _)).trans (box_comm _ _)

theorem scaled_shift_norm_sq (g : LinearGroup p j) (s) :
    norm2 (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 =
      2 * ϱ ^ 2 * (j * dyadicScale η) + norm2 (O.Z.F γ (generatorPencil g s)) ^ 2 := by
  rw [← O.norm_graph_map, (matches_growth_and_graph_smul_up h hG hq g s).2]
  exact norm_sq_box_smul_pencil_sum h hG g (weighted_form_orthogonal_to_pair O h hG g hq.weight3 (generator_pencil_ne_zero g s))
    (gram_partition_pencil_generator_eq_zero h hG hq g · s) ϱ

theorem norm_from_zero_lift_formula (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    norm2 (fibreInterp p C (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * dyadicScale η) + norm2 (ratIndicator O γ g C s) ^ 2 := by
  rw [← O.norm_graph_map, (fibre_interp_mem_and_graph_eq h hG hq g C s).2, norm_sq_box_smul_pencil_sum h hG g (rat_indicator_orthogonal_to_pair h hG hq.weight3 g C s) fun i =>
    gram_projective_op_eq_zero (O.opposite_growth_lower_sum_except h hG g i) (fun v _ =>
      ⟨gram_partition_pencil_generator_eq_zero h hG hq g i v, (inner_comm _ _).trans (O.lowElement_cancels_and_orthogonal h hG hq.weight3 g i (generator_pencil_ne_zero g v)).2⟩) s]
  push_cast; ring

theorem dist_fibre_interp_card_smul_eq (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (fibreInterp p C (scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (ratIndicator O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (generatorPencil g s)) := by
  rw [← O.graphSubgroup_dist h hG (fibre_interp_mem_and_graph_eq h hG hq g C s).1
      ((isSubcone_and_isClosed h hG g).1.smul _ _ (matches_growth_and_graph_smul_up h hG hq g s).1.mem_hom_iff_intertwines), (fibre_interp_mem_and_graph_eq h hG hq g C s).2,
    O.transfer_smul2, (matches_growth_and_graph_smul_up h hG hq g s).2, smul_box (C.card : ℝ≥0), smul_smul,
    ← O.Z.F_smul_weight hq.weight3 _ (generator_pencil_ne_zero g s)]
  exact (eq_zero_of_zsmul_eq_zero O h hG g).dist_box_eq_of_compatible ((eq_zero_of_zsmul_eq_zero O h hG g).orthogonal_to_both_projective_op (fun v _ =>
    weighted_form_orthogonal_to_pair O h hG g hq.weight3 (generator_pencil_ne_zero g v)) s)
    (weighted_form_orthogonal_to_pair O h hG g (hq.smul h hG (C.card : ℝ≥0)).weight3 (generator_pencil_ne_zero g s)) _

end AuxiliaryTheory.PrimeCoordinates.ProjectiveGram
