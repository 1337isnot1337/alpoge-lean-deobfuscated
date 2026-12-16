/- Reading edition
Evaluates the standard projective pencil at zero and one, then combines lift estimates to
control shifted first and middle limits, finite slope growth, and distances of
interpolated windowed fields.
-/

module
public import P.AuxiliaryBounds.T.ThreePointPencilSupportLimits
import all P.AuxiliaryBounds.P.ProjectiveFibreInterpolationLemmas
import all P.AuxiliaryBounds.I.InterpolatedLiftsAndTruncatedEnergy

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.WindowEstimates
open _root_.AuxiliaryTheory
open MetricCone CompleteCATZeroSpace PrimeCoordinates Pigeonhole2
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j}
  [W.IsDense] {O : GrowthLiftData D η l G} (h : PrimeCoordinates.WindowBounds p η l) (hG : Good D η l j G) {c : ℝ≥0}
  {γ : ℝ → ℝ≥0} {q : DigitFamily W (j + 1)}

abbrev firstEvenForm (p j : ℕ) : SampleDomain → ZMod (p ^ (j + 1)) := evenForm (basisImage (1 : LinearGroup p j) 0)
abbrev secondEvenForm (p j : ℕ) : SampleDomain → ZMod (p ^ (j + 1)) := evenForm (basisImage (1 : LinearGroup p j) 1)

theorem projective_form_zero (X Y : SampleDomain → ZMod (p ^ (j + 1))) :
    projectiveForm X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  funext; simp [projectiveForm]

theorem projective_form_one (X Y : SampleDomain → ZMod (p ^ (j + 1))) :
    projectiveForm X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  funext; simp [projectiveForm, ZMod.val_one]

theorem unit_generator_pencil_zero : unitGeneratorPencil j ((0 : ZMod p) : OnePoint (ZMod p)) = reduceCoeffs (basisImage (1 : LinearGroup p j) 0) := by
  show reduceCoeffs (basisImage (1 : LinearGroup p j) 0) + (0 : ZMod p) • reduceCoeffs (basisImage (1 : LinearGroup p j) 1) = _
  rw [zero_smul, add_zero]

include h hG
theorem lift_of_outside_or_embedded_point (hq : O.Lift c γ q) {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ threePoints p ∨ ∃ t, embed2 p t = s) :
    let z := threePointCase (q (firstEvenForm p j)) (q (fun ω => firstEvenForm p j ω + secondEvenForm p j ω) ⊞₂ c • G.up (j + 1) (secondEvenForm p j))
      (q (secondEvenForm p j))
    supportFiberLimit p (threePoints p) z s ∈ eventualGramLiftClosure G 1 ∧
      O.inducedMap (supportFiberLimit p (threePoints p) z s) = threePointFiberLimit O γ s ⊞₂ (c + c) • V' O 1 := by
  have hP : preservesFirstTwoSpan (1 : LinearGroup p j) := rfl
  have h₀ := cycle_label_step_even_form_zero h hG hq 1
  rw [← unit_generator_pencil_zero] at h₀
  have h₁ := cycle_label_step_scaled_shift_family h hG hq hP ((1 : ZMod p) : OnePoint (ZMod p))
  simp only [generatorShiftedStep, component2, projective_form_one] at h₁
  exact saturated_of_lift_base h hG hq.weight3 hP h₀ h₁ (cycle_label_step_even_form_one h hG hq 1) (add_zero _) (by rw [zero_add]) hs

theorem lift_at_supported_or_rational_point (hq : O.Lift c γ q) {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ threePoints p ∨ ∃ t, embed2 p t = s) :
    let z := threePointCase (q (firstEvenForm p j) ⊞₂ c • G.up (j + 1) (secondEvenForm p j)) (q fun ω => firstEvenForm p j ω + secondEvenForm p j ω)
      (q (secondEvenForm p j))
    supportFiberLimit p (threePoints p) z s ∈ eventualGramLiftClosure G 1 ∧
      O.inducedMap (supportFiberLimit p (threePoints p) z s) = threePointFiberLimit O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, e₀, e₁, b₀, b₁, hP⟩ := exists_projective_change_of_generators (1 : LinearGroup p j) ((1 : ZMod p) : OnePoint (ZMod p))
  have h₀ := cycle_label_step_scaled_shift_family h hG hq hP ((0 : ZMod p) : OnePoint (ZMod p))
  simp only [generatorShiftedStep, component2, projective_form_zero] at h₀
  have h₁ := cycle_label_step_even_form_zero h hG hq g
  rw [b₀, e₀, projective_form_one] at h₁
  have h₂ := cycle_label_step_even_form_one h hG hq g
  rw [b₁, e₁] at h₂
  exact saturated_of_lift_base h hG hq.weight3 hP h₀ h₁ h₂ (add_zero _) (by rw [add_zero]) hs

theorem lifted_pair_shift_mem_growth_closure (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (firstEvenForm p j) ⊞₂ q (secondEvenForm p j)) ⊞₂ generatorShiftedStep q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ eventualGramLiftClosure G 1 ∧
      O.inducedMap u = O.Z.F (γ + γ) (unitGeneratorPencil j s) ⊞₂ O.Z.F γ (unitGeneratorPencil j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  intro u
  obtain ⟨hFirstNondeg, hSecondNondeg, ind⟩ := nondegenerate_pair_iff.1 (nondegenerate_shear (nondegenerate_even_form_pair_zero_one (1 : LinearGroup p j))
    (s : OnePoint (ZMod p))).1
  have hOrbit := O.lift_smul_up h hG c
  have hBox := hq.box h hG hq
  have shift := Le.shift_nsmul hq.symmetric2.eqv hq.symmetric2.eqv (hq.mono h hG hq le_rfl fun _ _ => le_rfl) s.val
    (nondegenerate_even_form_pair_zero_one 1)
  simp only [nsmul_eq_mul] at shift
  have swap := (indep_product_formulas ind (hq.symmetric2.outputNode _ hFirstNondeg) (hq.symmetric2.outputNode _ hFirstNondeg) (hBox.symmetric2.outputNode _ hFirstNondeg)
    (hq.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hFirstNondeg) (hq.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hFirstNondeg) (hq.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hSecondNondeg) (hOrbit.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hSecondNondeg)).2.2
  have e : u = generatorShiftedStep (fun E => q E ⊞₂ q E) (fun E => q E ⊞₂ c • G.up (j + 1) E) 1 s := by
    show (q (firstEvenForm p j) ⊞₂ q (secondEvenForm p j)) ⊞₂ _ = _
    rw [← shift]
    exact swap
  obtain ⟨hu, hgr⟩ := shifted_step_lifts_growth_and_graph h hG hBox (hq.box h hG hOrbit) 1 s
  rw [e, hgr, add_zero]
  exact ⟨DigitPartitions.mem_closure_of_eventually_matches_growth hu, rfl⟩

theorem dist_rat_indicator_le (s : ZMod p) :
    let γ := (lo η l).toNNReal • windowWeight η l
    dist (ratIndicator O γ 1 (primeFieldThreePoints p) s) (O.Z.F (γ + γ) (unitGeneratorPencil j s) ⊞₂ O.Z.F γ (unitGeneratorPencil j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * logWindowWidth η := by
  intro γ
  have hEtaPos := h.hEtaPos
  have hComponent9 := h.hComponent9
  have hCoeffAbsSum := h.one_le_l
  have hγ : isAdmissibleWeight p γ := (is_admissible_weight_window_weight η l).smul _
  have ratio : 1 ≤ (1 + η / 2) / (1 - η / 4) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hDyadicScaleNonneg : 0 ≤ logWindowWidth η := Real.log_nonneg ratio
  have hk : 2 * Real.exp (logWindowWidth η) ≤ ((primeFieldThreePoints p).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    rw [card_prime_field_three_points, logWindowWidth, Real.exp_log (by linarith), NNReal.coe_one, mul_one, ← mul_div_assoc,
      div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have e : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * windowWeight η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (lo_pos h).le]
  have pa := fun μ => scaled_window_weight_bounds_and_formulas h le_rfl hk e μ
  have bound : ∀ {a a' d}, d ≠ 0 → isAdmissibleWeight p a → isAdmissibleWeight p a' →
      (∀ μ, |(a μ : ℝ) - a' μ| = |(μ - lo η l) * (windowWeight η l μ : ℝ)|) →
      dist (O.Z.F a d) (O.Z.F a' d) ^ 2 ≤ (η * l) ^ 2 * logWindowWidth η := fun hd ha ha' eq => by
    have b := dist_embed_le_sqrt_sum O.Z (O.extendedGroupLaw h hG) h hd ha ha' (c := η * l)
      (mul_pos hEtaPos (by linarith)).le fun μ _ => (eq μ).trans_le <| by
      by_cases hw : μ ∈ joinShiftedUnit η l
      · rw [window_indicator_eq_one_of_mem hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (by linarith [hw.1])]
        linarith [hw.2, mul_pos hEtaPos (by linarith : (0 : ℝ) < l),
          show hi2 η l - lo η l = 3 * η * l / 4 by simp only [hi2, lo]; ring]
      · simp [window_indicator_eq_zero_of_not_mem hw]
    simpa [mul_pow, Real.sq_sqrt hDyadicScaleNonneg] using pow_le_pow_left₀ dist_nonneg b 2
  have hd := linear_independent_pencil_line_companion (independent_survives (1 : LinearGroup p j)) (s : OnePoint (ZMod p))
  rw [rat_indicator_eq_box_of_weight_bounds (O := O) hγ 1 (primeFieldThreePoints p) (fun μ _ => (pa μ).1) (s : OnePoint (ZMod p))]
  have hGammaEstimate := dist_sq_box_eq_sum_of_linear_independent O.Z hd (scaled_weight_sub_id_admissible hγ (primeFieldThreePoints p).card) (support_restricted_id_admissible hγ)
    (hγ.add hγ) hγ
  refine (le_of_eq hGammaEstimate).trans
    ((add_le_add (bound (hd.ne_zero 0) (scaled_weight_sub_id_admissible hγ _) (hγ.add hγ) fun μ => ?_)
      (bound (hd.ne_zero 1) (support_restricted_id_admissible hγ) hγ fun μ => ?_)).trans (le_of_eq (by ring)))
  · rw [(pa μ).2.1, Pi.add_apply, NNReal.coe_add, e μ, card_prime_field_three_points, ← abs_neg]
    congr 1
    push_cast
    ring
  · rw [(pa μ).2.2, e μ]
    congr 1
    push_cast
    ring

theorem window_lift_at_finite_point (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • windowWeight η l) q) (s : ZMod p) :
    let y : DigitFamily W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (supportFiberLimit p (threePoints p)
        (threePointCase (q (firstEvenForm p j)) (q (fun ω => firstEvenForm p j ω + secondEvenForm p j ω) ⊞₂ y (secondEvenForm p j)) (q (secondEvenForm p j))) (embed2 p s))
      ((q (firstEvenForm p j) ⊞₂ q (secondEvenForm p j)) ⊞₂ generatorShiftedStep q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * logWindowWidth η := by
  intro y
  have hγ : isAdmissibleWeight p ((lo η l).toNNReal • windowWeight η l) := (is_admissible_weight_window_weight η l).smul _
  obtain ⟨m₁, g₁⟩ := lift_of_outside_or_embedded_point h hG hq (s := embed2 p (s : OnePoint (ZMod p))) (Or.inr ⟨_, rfl⟩)
  obtain ⟨m₂, g₂⟩ := lifted_pair_shift_mem_growth_closure h hG hq s
  rw [← O.dist_map_map h hG m₁ m₂, g₁, g₂, three_point_fiber_limit_embedding]
  have T := Pigeonhole2.eq_zero_of_zsmul_eq_zero O h hG 1
  rw [T.dist_box_eq_of_compatible (rat_indicator_is_fiber_stable (O := O) h hG hγ 1 (primeFieldThreePoints p) s) (T.orthogonal_to_both_box
    (admissible_image_is_fiber_stable O h hG 1 (hγ.add hγ) (generator_pencil_ne_zero 1 (s : OnePoint (ZMod p))))
    (admissible_image_is_fiber_stable O h hG 1 hγ (generator_pencil_ne_zero 1 OnePoint.infty)))]
  exact dist_rat_indicator_le h hG s

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.WindowEstimates
