/- Reading edition
Builds scaled shift families along a projective pencil of generator forms, showing they
are nonzero, stay orthogonal to both generators, satisfy growth matching, and have
explicit squared norms and distances.
-/

module

public import P.AuxiliaryBounds.H.HeightModuleReexport
public import P.AuxiliaryBounds.P.ProjectiveFibreInterpolationLemmas
public import P.AuxiliaryBounds.P.PencilGeneratorChangeModP

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Pigeonhole2
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j}

theorem finsetBoxSum_pair {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (u : ℕ → X) :
    coneSum ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  rw [show coneSum ({0, 1} : Finset ℕ) u =
      coneSum {0, 1} fun i => if i ∈ ({0, 1} : Finset ℕ) then u i else 0 by
    unfold coneSum; congr 1; exact List.map_congr_left fun i hi => by simp [Finset.mem_toList.1 hi],
    LinearCombinations.finset_box_sum_of_subset_pair (by decide) subset_rfl fun i hi => by simp [hi]]
  simp

abbrev twoCoordinateWeight (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)

abbrev generatorPencil (g : LinearGroup p j) (s : OnePoint (ZMod p)) : CoordSpace p := pencilLine p (reduceCoeffs (basisImage g 0)) (reduceCoeffs (basisImage g 1)) s

abbrev generatorShiftedStep (q y : DigitFamily W (j + 1)) (g : LinearGroup p j) : OnePoint (ZMod p) → W.M.F :=
  component2 q y (evenForm (basisImage g 0)) (evenForm (basisImage g 1))

theorem generator_pencil_ne_zero (g : LinearGroup p j) (s) : generatorPencil g s ≠ 0 := pencil_line_ne_zero_of_linear_independent (independent_survives g) s

theorem IsEventualGramLift.mem_growth_matching_closure {g : LinearGroup p j} {β} {u : W.M.F} (hu : IsEventualGramLift G g β u) : u ∈ eventualGramLiftClosure G g :=
  AuxiliaryTheory.PrimeCoordinates.IsEventualGramLift.mem_hom_iff_intertwines hu

variable [W.IsDense] (O : GrowthLiftData D η l G) (h : WindowBounds p η l) (hG : Good D η l j G)

abbrev V' (g : LinearGroup p j) : O.T.N.F := O.G' (basisImage g 0) ⊞₂ O.G' (basisImage g 1)

abbrev IsFiberStable (g : LinearGroup p j) : O.T.N.F → Prop :=
  OrthogonalToBoth (O.G' (basisImage g 0)) (O.coordinateOpposite g 0) (O.G' (basisImage g 1)) (O.coordinateOpposite g 1)

include h hG

theorem eqv_up2 : Eqv (G.up (j + 1)) := (Good.up_properties_of_le h hG (n := j + 1) (Nat.le_succ j)).1.eqv

theorem eq_zero_of_zsmul_eq_zero (g : LinearGroup p j) : OrthogonalOppositePairs (O.G' (basisImage g 0)) (O.coordinateOpposite g 0) (O.G' (basisImage g 1)) (O.coordinateOpposite g 1) :=
  ⟨O.is_opposite_growth_coordinate h hG g 0, O.is_opposite_growth_coordinate h hG g 1,
    (O.is_opposite_growth_coordinate h hG g 0).compatible_iff_params_ok.1 ((O.growth_coordinate_opposite_and_cancellation h hG g 0).2 _ (is_adapted_other_generator_forms (eqv_up2 h hG) g)).1⟩

theorem admissible_image_is_fiber_stable (g : LinearGroup p j) {γ} (hγ : isAdmissibleWeight p γ) {d : CoordSpace p} (hd : d ≠ 0) :
    IsFiberStable O g (O.Z.F γ d) :=
  ⟨(O.is_opposite_growth_coordinate h hG g 0).compatible_iff_params_ok.1 (O.cancels_on_steps_f_and_gram_opposite_zero h hG hγ g 0 hd).1,
    (O.is_opposite_growth_coordinate h hG g 1).compatible_iff_params_ok.1 (O.cancels_on_steps_f_and_gram_opposite_zero h hG hγ g 1 hd).1⟩

theorem orthogonality_of_coordinate_separation2 {y : W.M.F} (hy : SupportedAwayFromDigits p j y) : IsFiberStable O 1 (O.inducedMap y) :=
  ⟨(O.is_opposite_growth_coordinate h hG 1 0).compatible_iff_params_ok.1 ((O.growth_coordinate_opposite_and_cancellation h hG 1 0).2 y (SupportedAwayFromDigits.agreeOff hy 0)).1,
    (O.is_opposite_growth_coordinate h hG 1 1).compatible_iff_params_ok.1 ((O.growth_coordinate_opposite_and_cancellation h hG 1 1).2 y (SupportedAwayFromDigits.agreeOff hy 1)).1⟩

theorem lift_smul_up (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := O.lift_smul_up h hG ϱ

theorem norm_sq_generator_pair (g : LinearGroup p j) : norm2 (V' O g) ^ 2 = 2 * (j * logWindowWidth η) := by
  rw [V', MetricCone.normOf_box_sq, ← MetricCone.inner_self, ← MetricCone.inner_self, O.gram_growth_survives_self h hG g 0, O.gram_growth_survives_self h hG g 1]
  change _ + 2 * pairing2 (O.G' (basisImage g 0)) (O.inducedMap _) = _
  rw [((O.growth_coordinate_opposite_and_cancellation h hG g 0).2 _ (is_adapted_other_generator_forms (eqv_up2 h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : DigitFamily W (j + 1)}

abbrev ratIndicator (O : GrowthLiftData D η l G) (γ : ℝ → ℝ≥0) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := fibreInterp p C fun v => O.Z.F γ (generatorPencil g v)

theorem rat_indicator_is_fiber_stable (hγ : isAdmissibleWeight p γ) (g : LinearGroup p j) (C) (s) : IsFiberStable O g (ratIndicator O γ g C s) :=
  (eq_zero_of_zsmul_eq_zero O h hG g).orthogonal_to_both_fibre_interp (fun v _ => admissible_image_is_fiber_stable O h hG g hγ (generator_pencil_ne_zero g v)) s

private theorem norm_sq_box_smul_generator_pair (g : LinearGroup p j) {x : O.T.N.F} (hx : IsFiberStable O g x)
    (hi : ∀ i, pairing2 x (O.G' (basisImage g i)) = 0) (c : ℝ≥0) :
    norm2 (x ⊞₂ c • V' O g) ^ 2 = 2 * c ^ 2 * (j * logWindowWidth η) + norm2 x ^ 2 := by
  rw [MetricCone.normOf_box_sq, normOf_smul, mul_pow, norm_sq_generator_pair O h hG g, inner_smul_right2,
    (eq_zero_of_zsmul_eq_zero O h hG g).vectorJet_gram_V_and_orthogonal hx.1, hi 0, hi 1]
  ring

variable (hq : O.Lift ϱ γ q)
include hq

private theorem gram_pencil_image_generator_eq_zero (g : LinearGroup p j) (i : ℕ) (s) : pairing2 (O.Z.F γ (generatorPencil g s)) (O.G' (basisImage g i)) = 0 := by
  have k := O.cancels_on_steps_f_and_gram_opposite_zero h hG hq.weight3 g i (generator_pencil_ne_zero g s)
  have e : pairing2 _ (O.G' (basisImage g i)) + pairing2 _ (O.coordinateOpposite g i) = 0 := (O.is_opposite_growth_coordinate h hG g i).compatible_iff_params_ok.1 k.1
  rw [inner_comm _ (O.coordinateOpposite g i), k.2] at e; linarith

theorem shifted_step_lifts_growth_and_graph (hq' : O.Lift ϱ γ' q') (g : LinearGroup p j) (s) :
    IsEventualGramLift G g (twoCoordinateWeight ϱ) (generatorShiftedStep q q' g s) ∧
    O.inducedMap (generatorShiftedStep q q' g s) = O.Z.F γ (generatorPencil g s) ⊞₂ O.Z.F γ' (generatorPencil g (companionPoint s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', hg'⟩ := exists_projective_change_of_generators g s
  have hEval : generatorShiftedStep q q' g s = q (evenForm (basisImage g' 0)) ⊞₂ q' (evenForm (basisImage g' 1)) := by
    simp only [generatorShiftedStep, component2, hg'.line, hg'.hFormOne]
  have hd₀ : reduceCoeffs (basisImage g' 0) ≠ 0 := hg'.coeff_zero_eq3 ▸ generator_pencil_ne_zero g s
  have hd₁ : reduceCoeffs (basisImage g' 1) ≠ 0 := hg'.coeff_one_eq ▸ generator_pencil_ne_zero g (companionPoint s)
  have hUZero := hq.eventually_matches_growth_apply h hG g' 0
  have hu₁ := hq'.eventually_matches_growth_apply h hG g' 1
  have hw : ∀ i, twoCoordinateWeight ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  refine ⟨hEval ▸ AuxiliaryTheory.PrimeCoordinates.IsEventualGramLift.congr h hG (AuxiliaryTheory.PrimeCoordinates.IsEventualGramLift.box h hG hUZero hu₁)
    (signed_coordinate_sum_eq_of_span_eq h hG g' g {0, 1} {0, 1} hg'.span ϱ _ _ hw hw), ?_⟩
  rw [hEval, O.map_box2 h hG hUZero.mem_hom_iff_intertwines hu₁.mem_hom_iff_intertwines, hq.map_apply_even_linear_form h hG hd₀, hq'.map_apply_even_linear_form h hG hd₁,
    (eq_zero_of_zsmul_eq_zero O h hG g').box_translation_interchange (admissible_image_is_fiber_stable O h hG g' hq.weight3 hd₀) (admissible_image_is_fiber_stable O h hG g' hq'.weight3 hd₁),
    hg'.coeff_zero_eq3, hg'.coeff_one_eq]
  congr 2
  simp only [V']
  rw [← O.map_box2 h hG (GrowthLiftData.eventually_matches_growth_up h hG g' 0).mem_hom_iff_intertwines (GrowthLiftData.eventually_matches_growth_up h hG g' 1).mem_hom_iff_intertwines,
    ← O.map_box2 h hG (GrowthLiftData.eventually_matches_growth_up h hG g 0).mem_hom_iff_intertwines (GrowthLiftData.eventually_matches_growth_up h hG g 1).mem_hom_iff_intertwines,
    hg'.line, hg'.hFormOne]
  have key := Le.shift_nsmul (eqv_up2 h hG) (eqv_up2 h hG)
    (Good.up_properties_of_le h hG (n := j + 1) (Nat.le_succ j)).2.1
  induction s using OnePoint.rec with
  | infty => simp only [projectiveForm, projectiveCompanion]; rw [box_comm]
  | coe s =>
    simp only [projectiveForm, projectiveCompanion]
    simpa only [nsmul_eq_mul] using congrArg O.inducedMap (key s.val (nondegenerate_even_form_pair_zero_one g))

theorem shifted_step_up_growth_and_graph (g : LinearGroup p j) (s) :
    IsEventualGramLift G g (twoCoordinateWeight ϱ) (generatorShiftedStep q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.inducedMap (generatorShiftedStep q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (generatorPencil g s) ⊞₂ ϱ • V' O g := by
  have key := shifted_step_lifts_growth_and_graph h hG hq (O.lift_smul_up h hG ϱ) g s
  rwa [embed_base_eq_zero O.Z (generator_pencil_ne_zero g _), box_zero] at key

theorem fibre_interp_mem_closure_and_graph (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    fibreInterp p C (generatorShiftedStep q (fun E => ϱ • G.up (j + 1) E) g) s ∈ eventualGramLiftClosure G g ∧
    O.inducedMap (fibreInterp p C (generatorShiftedStep q (fun E => ϱ • G.up (j + 1) E) g) s) =
      ratIndicator O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (shifted_step_up_growth_and_graph h hG hq g v).1
  refine ⟨(AuxiliaryTheory.PrimeCoordinates.IsEventualGramLift.eval2 h hG C mem s).mem_hom_iff_intertwines, ?_⟩
  show O.T.inducedMap.toFiltration3 (fibreInterp p C _ s) = _
  rw [map_fibre_interp h hG O.T C mem s, projective_op_congr C s (fun v _ => (shifted_step_up_growth_and_graph h hG hq g v).2)]
  exact (eq_zero_of_zsmul_eq_zero O h hG g).fibre_interp_box_smul_pair (fun v _ => admissible_image_is_fiber_stable O h hG g hq.weight3 (generator_pencil_ne_zero g v)) _ s

theorem split (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, SupportedAwayFromDigits p j (y v)) (s) :
    fibreInterp p C (fun v => generatorShiftedStep q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      fibreInterp p C (generatorShiftedStep q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ fibreInterp p C y s := by
  have T := eq_zero_of_zsmul_eq_zero O h hG 1
  have hOneAux := fun v => admissible_image_is_fiber_stable O h hG 1 hq.weight3 (generator_pencil_ne_zero (1 : LinearGroup p j) v)
  have hVAux := fun v hWitness => orthogonality_of_coordinate_separation2 O h hG (hy v hWitness)
  have hBoxMem := fun v (_ : v ∈ C) => (shifted_step_up_growth_and_graph h hG hq 1 v).1
  have my := fun v hWitness => eventually_matches_zero_of_avoids_levels h hG 1 (hy v hWitness)
  have hBox := fun v hWitness => IsEventualGramLift.box h hG (hBoxMem v hWitness) (my v hWitness)
  have e : ∀ v ∈ C, O.inducedMap (generatorShiftedStep q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      (O.Z.F γ (generatorPencil 1 v) ⊞₂ O.inducedMap (y v)) ⊞₂ ϱ • V' O 1 := fun v hWitness => by
    rw [O.map_box2 h hG (hBoxMem v hWitness).mem_hom_iff_intertwines (my v hWitness).mem_hom_iff_intertwines, (shifted_step_up_growth_and_graph h hG hq 1 v).2,
      box_comm _ (O.inducedMap (y v)), ← T.box_assoc2 (hVAux v hWitness) (hOneAux v), box_comm (O.inducedMap (y v))]
  have fx := IsEventualGramLift.eval2 h hG C hBoxMem s
  have hFiber := IsEventualGramLift.eval2 h hG C my s
  refine O.eq_of_map_eq h hG (IsEventualGramLift.eval2 h hG C hBox s).mem_hom_iff_intertwines (IsEventualGramLift.box h hG fx hFiber).mem_hom_iff_intertwines ?_
  rw [O.map_box2 h hG fx.mem_hom_iff_intertwines hFiber.mem_hom_iff_intertwines, (fibre_interp_mem_closure_and_graph h hG hq 1 C s).2]
  change O.T.inducedMap.toFiltration3 _ = _ ⊞₂ O.T.inducedMap.toFiltration3 _
  rw [map_fibre_interp h hG O.T C hBox s, map_fibre_interp h hG O.T C my s, projective_op_congr C s e]
  show _ = _ ⊞₂ fibreInterp p C (fun v => O.inducedMap (y v)) s
  rw [T.fibre_interp_box_smul_pair (z := fun v => O.Z.F γ (generatorPencil 1 v) ⊞₂ O.inducedMap (y v))
      (fun v hWitness => T.orthogonal_to_both_box (hOneAux v) (hVAux v hWitness)),
    (O.Z.fibre_interp_add_of_fixed (independent_survives 1) hq.weight3 C _ (fun v hWitness => O.is_cancelled_all_map_of_disjoint_support h hG (hy v hWitness)) s).1]
  exact ((congrArg (· ⊞₂ _) (box_comm _ _)).trans
    (T.box_assoc2 (T.orthogonal_to_both_fibre_interp hVAux s) (rat_indicator_is_fiber_stable h hG hq.weight3 1 C s) _)).trans (box_comm _ _)

theorem norm_sq_generator_shifted_step (g : LinearGroup p j) (s) :
    norm2 (generatorShiftedStep q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 =
      2 * ϱ ^ 2 * (j * logWindowWidth η) + norm2 (O.Z.F γ (generatorPencil g s)) ^ 2 := by
  rw [← O.norm_from_zero_map, (shifted_step_up_growth_and_graph h hG hq g s).2]
  exact norm_sq_box_smul_generator_pair h hG g (admissible_image_is_fiber_stable O h hG g hq.weight3 (generator_pencil_ne_zero g s))
    (gram_pencil_image_generator_eq_zero h hG hq g · s) ϱ

theorem norm_from_zero_lift_formula (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    norm2 (fibreInterp p C (generatorShiftedStep q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * logWindowWidth η) + norm2 (ratIndicator O γ g C s) ^ 2 := by
  rw [← O.norm_from_zero_map, (fibre_interp_mem_closure_and_graph h hG hq g C s).2, norm_sq_box_smul_generator_pair h hG g (rat_indicator_is_fiber_stable h hG hq.weight3 g C s) fun i =>
    gram_fibre_interp_eq_zero (O.is_opposite_growth_coordinate h hG g i) (fun v _ =>
      ⟨gram_pencil_image_generator_eq_zero h hG hq g i v, (inner_comm _ _).trans (O.cancels_on_steps_f_and_gram_opposite_zero h hG hq.weight3 g i (generator_pencil_ne_zero g v)).2⟩) s]
  push_cast; ring

theorem dist_fibre_interp_eq_dist_rat_indicator (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (fibreInterp p C (generatorShiftedStep q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • generatorShiftedStep q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (ratIndicator O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (generatorPencil g s)) := by
  rw [← O.dist_map_map h hG (fibre_interp_mem_closure_and_graph h hG hq g C s).1
      ((growth_matching_closure_flat_and_closed h hG g).1.smul _ _ (shifted_step_up_growth_and_graph h hG hq g s).1.mem_hom_iff_intertwines), (fibre_interp_mem_closure_and_graph h hG hq g C s).2,
    O.transfer_smul2, (shifted_step_up_growth_and_graph h hG hq g s).2, smul_box (C.card : ℝ≥0), smul_smul,
    ← O.Z.F_smul_weight hq.weight3 _ (generator_pencil_ne_zero g s)]
  exact (eq_zero_of_zsmul_eq_zero O h hG g).dist_box_eq_of_compatible ((eq_zero_of_zsmul_eq_zero O h hG g).orthogonal_to_both_fibre_interp (fun v _ =>
    admissible_image_is_fiber_stable O h hG g hq.weight3 (generator_pencil_ne_zero g v)) s)
    (admissible_image_is_fiber_stable O h hG g (hq.smul h hG (C.card : ℝ≥0)).weight3 (generator_pencil_ne_zero g s)) _

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Pigeonhole2
