/- Reading edition
Under WindowParams and Good, shows growth closure and O.inducedMap on shifted lifts and
finite-slope sums, bounding interpolatedWeightedPencil and lift dist^2 by 2(ηl)^2 windowLogWidth η.
-/

module
public import P.CoordinateModels.B.BalancedThreePointGrowthInterpolation
import all P.PrimeCoordinates.P.ProjectiveInterpolationOrthogonality
import all P.PrimeCoordinates.W.WindowAndEnergyLiftInterpolation

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.ThreePointGrowth
open MetricCone CompleteCATZeroSpace PrimeCoordinates ProjectiveLifts
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j} [W.IsDense]
  {O : GrowthActionCompatibility D η l G} (h : PrimeCoordinates.WindowParams p η l) (hG : Good D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : LevelFunction W (j + 1)}

abbrev firstStandardForm (p j : ℕ) : SampleDomain → ZMod (p ^ (j + 1)) := evenLinearForm (basisImage (1 : LinearGroup p j) 0)
abbrev secondStandardForm (p j : ℕ) : SampleDomain → ZMod (p ^ (j + 1)) := evenLinearForm (basisImage (1 : LinearGroup p j) 1)

theorem projectiveForm_zero (X Y : SampleDomain → ZMod (p ^ (j + 1))) : projectiveForm X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  simp [projectiveForm]
theorem projectiveForm_one (X Y : SampleDomain → ZMod (p ^ (j + 1))) :
    projectiveForm X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  simp [projectiveForm, ZMod.val_one]
theorem standardPencil_zero : standardPencil j ((0 : ZMod p) : OnePoint (ZMod p)) = reduceCoeffs (basisImage (1 : LinearGroup p j) 0) := by simp [standardPencil, ProjectiveLifts.generatorPencil, pencilLine]

include h hG
theorem lift_middle_shift_limit (hq : O.Lift c γ q) {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ threePoints p ∨ ∃ t, embed2 p t = s) :
    let z := threePointFun (q (firstStandardForm p j)) (q (fun ω => firstStandardForm p j ω + secondStandardForm p j ω) ⊞₂ c • G.up (j + 1) (secondStandardForm p j)) (q (secondStandardForm p j))
    supportFiberLimit p (threePoints p) z s ∈ growthMatchingClosure G 1 ∧ O.inducedMap (supportFiberLimit p (threePoints p) z s) = pencilSupportLimit O γ s ⊞₂ (c + c) • V' O 1 := by
  have mid := filtrationConfiguration_of_lift_shifted h hG hq (g := 1) rfl (1 : ZMod p)
  rw [scaledShiftFamily, projectivePairSum, projectiveForm_one] at mid
  exact supportFiberLimit_of_balanced_configs h hG hq.admissible_weight rfl (standardPencil_zero (p := p) ▸ filtrationConfiguration_of_lift_first h hG hq 1) mid (filtrationConfiguration_of_lift_second h hG hq 1) (add_zero _)
    (by rw [zero_add]) hs

theorem lift_first_shift_limit (hq : O.Lift c γ q) {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ threePoints p ∨ ∃ t, embed2 p t = s) :
    let z := threePointFun (q (firstStandardForm p j) ⊞₂ c • G.up (j + 1) (secondStandardForm p j)) (q fun ω => firstStandardForm p j ω + secondStandardForm p j ω) (q (secondStandardForm p j))
    supportFiberLimit p (threePoints p) z s ∈ growthMatchingClosure G 1 ∧ O.inducedMap (supportFiberLimit p (threePoints p) z s) = pencilSupportLimit O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, f⟩ := exists_projective_generator_change (1 : LinearGroup p j) (1 : ZMod p)
  have mid := filtrationConfiguration_of_lift_shifted h hG hq (g := g) f.span (0 : ZMod p)
  have fst := filtrationConfiguration_of_lift_first h hG hq g
  have snd := filtrationConfiguration_of_lift_second h hG hq g
  rw [scaledShiftFamily, projectivePairSum, projectiveForm_zero] at mid
  rw [f.line, f.first_reduction, projectiveForm_one] at fst
  rw [f.second_line, f.second_reduction] at snd
  exact supportFiberLimit_of_balanced_configs h hG hq.admissible_weight f.span mid fst snd (add_zero _) (by rw [add_zero]) hs

theorem finite_slope_sum_growth_and_graph (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (firstStandardForm p j) ⊞₂ q (secondStandardForm p j)) ⊞₂ scaledShiftFamily q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ growthMatchingClosure G 1 ∧
      O.inducedMap u = O.Z.F (γ + γ) (standardPencil j s) ⊞₂ O.Z.F γ (standardPencil j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  have flat : scaledShiftFamily q q 1 (s : OnePoint (ZMod p)) = q (firstStandardForm p j) ⊞₂ q (secondStandardForm p j) := by
    simpa only [nsmul_eq_mul, scaledShiftFamily, projectivePairSum, projectiveForm, projectiveCompanion] using
      (hq.mono h hG hq le_rfl fun _ _ => le_rfl).shift_nsmul hq.symmetric2.eqv hq.symmetric2.eqv s.val (nondegenerate_transformed_pair 1)
  obtain ⟨mem, inducedMap⟩ := lifted_shift_growth_and_image h hG hq hq 1 (s : OnePoint (ZMod p))
  obtain ⟨mem', hInducedMap⟩ := single_lift_shift_growth_and_image h hG hq 1 (s : OnePoint (ZMod p))
  have ind := pencil_companion_independent (generator_forms_independent (1 : LinearGroup p j)) (s : OnePoint (ZMod p))
  have d₀ := ind.ne_zero 0
  have d₁ := ind.ne_zero 1
  have F₀ := O.transported_isOrtho h hG 1 hq.admissible_weight d₀
  have hOrthBoxEq := (orthogonal_subcones_box_identities (admissible_F_range_closed_under_operations O.Z d₀) (admissible_F_range_closed_under_operations O.Z d₁)
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact O.Z.gram_F_F_indep ha hb ind)
    ⟨γ, hq.admissible_weight, rfl⟩ ⟨γ, hq.admissible_weight, rfl⟩ ⟨γ, hq.admissible_weight, rfl⟩ (admissible_F_range_closed_under_operations O.Z d₁).zero).2.2
  have prod := (O.gram_two_generator_combo h hG ((O.ortho_set_closed h hG 1).box _ F₀ _ (O.transported_isOrtho h hG 1 hq.admissible_weight d₁)) F₀ c c c c).2
  rw [box_zero, box_zero, ← O.Z.F_add_weight hq.admissible_weight hq.admissible_weight d₀] at hOrthBoxEq
  rw [← smul_box, smul_box_smul_same] at prod
  rw [← flat]
  refine ⟨EventuallyMatchesGrowth.mem_growth_matching_closure (mem.box h hG mem'), ?_⟩
  rw [O.inducedMap_box h hG (EventuallyMatchesGrowth.mem_growth_matching_closure mem) (EventuallyMatchesGrowth.mem_growth_matching_closure mem'), inducedMap, hInducedMap, box_comm _ (c • V' O 1), box_comm _ (c • V' O 1)]
  exact prod.trans ((box_comm _ _).trans (congrArg (· ⊞₂ _) hOrthBoxEq))

theorem dist_sq_ratIndicator_le (s : ZMod p) :
    let γ := (lo η l).toNNReal • windowIndicator η l
    dist (interpolatedWeightedPencil O γ 1 (zeroOneInfinity2 p) s) (O.Z.F (γ + γ) (standardPencil j s) ⊞₂ O.Z.F γ (standardPencil j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * windowLogWidth η := by
  intro γ
  have hγ : isAdmissibleWeight p γ := (window_indicator_admissible η l).smul _
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * windowIndicator η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (lo_pos h).le]
  have three : 2 * Real.exp (windowLogWidth η) ≤ (zeroOneInfinity2 p).card * ((1 : ℝ≥0) : ℝ) := by
    rw [card_zeroOneInfinity]
    push_cast
    linarith [h.windowLogWidth_bounds.2.2, h.eta_lt_quarter]
  have weight3 := scaled_window_weight_formulas h le_rfl three eγ
  have ind := pencil_companion_independent (generator_forms_independent (1 : LinearGroup p j)) (s : OnePoint (ZMod p))
  have on := scaled_weight_excess_admissible hγ (zeroOneInfinity2 p).card
  have off := support_identity_weight_admissible hγ
  have size : 0 ≤ η * l := mul_nonneg h.eta_pos.le (by linarith [h.two_le_l])
  have hScaleNonneg : 0 ≤ windowLogWidth η := by linarith [h.windowLogWidth_bounds.1, h.eta_pos]
  have hWindowBound : ∀ μ, |(μ - lo η l) * windowIndicator η l μ| ≤ η * l * windowIndicator η l μ := fun μ => by
    by_cases hw : μ ∈ scaleWindow η l
    · rw [window_indicator_of_mem hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (sub_nonneg.2 hw.1.le)]
      have := hw.2
      rw [upperWindow] at this
      rw [lo]
      linarith
    · simp [window_indicator_of_not_mem hw]
  have b₀ := dist_F_le_mul_sqrt_windowLogWidth O.Z (O.measure_eq_logMeasure h hG) h (ind.ne_zero 0) on (hγ.add hγ) size fun μ _ => by
    refine (hWindowBound μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    rw [(weight3 μ).2.1, Pi.add_apply, NNReal.coe_add, eγ, card_zeroOneInfinity]
    push_cast
    ring
  have b₁ := dist_F_le_mul_sqrt_windowLogWidth O.Z (O.measure_eq_logMeasure h hG) h (ind.ne_zero 1) off hγ size fun μ _ => by
    refine (hWindowBound μ).trans_eq' (congrArg _ ?_)
    rw [(weight3 μ).2.2, eγ]
    push_cast
    ring
  rw [interpolated_pencil_eq_box hγ 1 _ (fun μ _ => (weight3 μ).1)]
  refine (dist_sq_box_independent_weights O.Z ind on off (hγ.add hγ) hγ).trans_le
    ((add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt hScaleNonneg]
  ring

theorem window_lift_finite_slope_estimate (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • windowIndicator η l) q) (s : ZMod p) :
    let y : LevelFunction W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (supportFiberLimit p (threePoints p) (threePointFun (q (firstStandardForm p j)) (q (fun ω => firstStandardForm p j ω + secondStandardForm p j ω) ⊞₂ y (secondStandardForm p j)) (q (secondStandardForm p j)))
      (embed2 p s)) ((q (firstStandardForm p j) ⊞₂ q (secondStandardForm p j)) ⊞₂ scaledShiftFamily q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * windowLogWidth η := by
  obtain ⟨mem, inducedMap⟩ := lift_middle_shift_limit h hG hq (.inr ⟨(s : OnePoint (ZMod p)), rfl⟩)
  obtain ⟨mem', hSlopeSumInducedMap⟩ := finite_slope_sum_growth_and_graph h hG hq s
  have T := compatibleOppositePairs_of_growth O h hG 1
  intro y
  rw [← O.inducedMap_dist h hG mem mem', inducedMap, hSlopeSumInducedMap, pencilSupportLimit_eq_interpolatedPencil, T.dist_box_eq_of_orthogonalToBoth (interpolated_weighted_pencil_orthogonal_to_pair h hG hq.admissible_weight 1 _ _)
    (T.orthogonal_to_both_box (weighted_form_orthogonal_to_pair O h hG 1 (hq.admissible_weight.add hq.admissible_weight) (generator_pencil_ne_zero _ _)) (weighted_form_orthogonal_to_pair O h hG 1 hq.admissible_weight (generator_pencil_ne_zero _ _)))]
  exact dist_sq_ratIndicator_le h hG s

end AuxiliaryTheory.CoordinateModels.ThreePointGrowth
