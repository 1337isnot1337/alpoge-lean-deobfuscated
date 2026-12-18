/- Reading edition
Defines the two standard coordinate forms from the identity generator, evaluates the
projective form and pencil at zero and one, and lifts shifted three-point limits into
growth-closure and window distance estimates.
-/

module
public import P.CoordinateModels.Z.ZeroOneInfinityPencils
import all P.PrimeCoordinates.F.FibreInterpolationOrthogonalPairs
import all P.PrimeCoordinates.I.InterpolatedLevelLiftEstimates

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WindowEstimates
open MetricCone CompleteCATZeroSpace PrimeCoordinates ProjectiveGram
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}
  [W.IsDense] {O : GrowthActionCompatibility D η l G} (h : PrimeCoordinates.WindowBounds p η l) (hG : Good D η l j G) {c : ℝ≥0}
  {γ : ℝ → ℝ≥0} {q : LevelFunction W (j + 1)}

abbrev firstStandardForm (p j : ℕ) : SampleDomain → ZMod (p ^ (j + 1)) := evenLinearForm (survives (1 : LinearGroup p j) 0)
abbrev secondStandardForm (p j : ℕ) : SampleDomain → ZMod (p ^ (j + 1)) := evenLinearForm (survives (1 : LinearGroup p j) 1)

theorem projectiveForm_zero (X Y : SampleDomain → ZMod (p ^ (j + 1))) :
    projectiveForm X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  funext; simp [projectiveForm]

theorem projectiveForm_one (X Y : SampleDomain → ZMod (p ^ (j + 1))) :
    projectiveForm X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  funext; simp [projectiveForm, ZMod.val_one]

theorem standardPencil_zero : standardPencil j ((0 : ZMod p) : OnePoint (ZMod p)) = reduceCoeffs (survives (1 : LinearGroup p j) 0) := by
  show reduceCoeffs (survives (1 : LinearGroup p j) 0) + (0 : ZMod p) • reduceCoeffs (survives (1 : LinearGroup p j) 1) = _
  rw [zero_smul, add_zero]

include h hG
theorem lift_middle_shift_limit (hq : O.Lift c γ q) {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ threePoints p ∨ ∃ t, embed2 p t = s) :
    let z := threePointFun (q (firstStandardForm p j)) (q (fun ω => firstStandardForm p j ω + secondStandardForm p j ω) ⊞₂ c • G.up (j + 1) (secondStandardForm p j))
      (q (secondStandardForm p j))
    supportFiberLimit p (threePoints p) z s ∈ growthMatchingClosure G 1 ∧
      O.inducedMap (supportFiberLimit p (threePoints p) z s) = pencilSupportLimit O γ s ⊞₂ (c + c) • V' O 1 := by
  have hP : preservesFirstTwoSpan (1 : LinearGroup p j) := rfl
  have h₀ := cycleLabelStep_first h hG hq 1
  rw [← standardPencil_zero] at h₀
  have h₁ := cycleLabelStep_shifted h hG hq hP ((1 : ZMod p) : OnePoint (ZMod p))
  simp only [scaledShiftFamily, component2, projectiveForm_one] at h₁
  exact saturated_of_lift_base h hG hq.weight3 hP h₀ h₁ (cycleLabelStep_second h hG hq 1) (add_zero _) (by rw [zero_add]) hs

theorem lift_first_shift_limit (hq : O.Lift c γ q) {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ threePoints p ∨ ∃ t, embed2 p t = s) :
    let z := threePointFun (q (firstStandardForm p j) ⊞₂ c • G.up (j + 1) (secondStandardForm p j)) (q fun ω => firstStandardForm p j ω + secondStandardForm p j ω)
      (q (secondStandardForm p j))
    supportFiberLimit p (threePoints p) z s ∈ growthMatchingClosure G 1 ∧
      O.inducedMap (supportFiberLimit p (threePoints p) z s) = pencilSupportLimit O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, e₀, e₁, b₀, b₁, hP⟩ := exists_projective_generator_change (1 : LinearGroup p j) ((1 : ZMod p) : OnePoint (ZMod p))
  have h₀ := cycleLabelStep_shifted h hG hq hP ((0 : ZMod p) : OnePoint (ZMod p))
  simp only [scaledShiftFamily, component2, projectiveForm_zero] at h₀
  have h₁ := cycleLabelStep_first h hG hq g
  rw [b₀, e₀, projectiveForm_one] at h₁
  have h₂ := cycleLabelStep_second h hG hq g
  rw [b₁, e₁] at h₂
  exact saturated_of_lift_base h hG hq.weight3 hP h₀ h₁ h₂ (add_zero _) (by rw [add_zero]) hs

theorem finite_slope_sum_growth_and_graph (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (firstStandardForm p j) ⊞₂ q (secondStandardForm p j)) ⊞₂ scaledShiftFamily q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ growthMatchingClosure G 1 ∧
      O.inducedMap u = O.Z.F (γ + γ) (standardPencil j s) ⊞₂ O.Z.F γ (standardPencil j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  intro u
  obtain ⟨hFirstNondeg, hSecondNondeg, ind⟩ := nondegenerate_pair_iff.1 (nondegenerate_shear (nondegenerate_transformed_pair (1 : LinearGroup p j))
    (s : OnePoint (ZMod p))).1
  have hOrbit := O.lift_smul_up_zero h hG c
  have hBox := hq.box h hG hq
  have shift := Le.shift_nsmul hq.symmetric2.eqv hq.symmetric2.eqv (hq.mono h hG hq le_rfl fun _ _ => le_rfl) s.val
    (nondegenerate_transformed_pair 1)
  simp only [nsmul_eq_mul] at shift
  have swap := (indep_product_formulas ind (hq.symmetric2.outputNode _ hFirstNondeg) (hq.symmetric2.outputNode _ hFirstNondeg) (hBox.symmetric2.outputNode _ hFirstNondeg)
    (hq.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hFirstNondeg) (hq.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hFirstNondeg) (hq.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hSecondNondeg) (hOrbit.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hSecondNondeg)).2.2
  have e : u = scaledShiftFamily (fun E => q E ⊞₂ q E) (fun E => q E ⊞₂ c • G.up (j + 1) E) 1 s := by
    show (q (firstStandardForm p j) ⊞₂ q (secondStandardForm p j)) ⊞₂ _ = _
    rw [← shift]
    exact swap
  obtain ⟨hu, hgr⟩ := matches_growth_and_graph_of_lift h hG hBox (hq.box h hG hOrbit) 1 s
  rw [e, hgr, add_zero]
  exact ⟨DigitPartitions.mem_growth_closure_of_matches hu, rfl⟩

theorem dist_rat_indicator_le (s : ZMod p) :
    let γ := (lo η l).toNNReal • windowIndicator η l
    dist (ratIndicator O γ 1 (zeroOneInfinity2 p) s) (O.Z.F (γ + γ) (standardPencil j s) ⊞₂ O.Z.F γ (standardPencil j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * dyadicScale η := by
  intro γ
  have hEtaPos := h.hEtaPos
  have hComponent9 := h.hComponent9
  have hCoeffAbsSum := h.one_le_scale
  have hγ : isAdmissibleWeight p γ := (window_indicator_admissible η l).smul _
  have ratio : 1 ≤ (1 + η / 2) / (1 - η / 4) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hDyadicScaleNonneg : 0 ≤ dyadicScale η := Real.log_nonneg ratio
  have hk : 2 * Real.exp (dyadicScale η) ≤ ((zeroOneInfinity2 p).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    rw [card_zeroOneInfinity, dyadicScale, Real.exp_log (by linarith), NNReal.coe_one, mul_one, ← mul_div_assoc,
      div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have e : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * windowIndicator η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (lo_pos h).le]
  have pa := fun μ => scaled_window_weight_formulas h le_rfl hk e μ
  have bound : ∀ {a a' d}, d ≠ 0 → isAdmissibleWeight p a → isAdmissibleWeight p a' →
      (∀ μ, |(a μ : ℝ) - a' μ| = |(μ - lo η l) * (windowIndicator η l μ : ℝ)|) →
      dist (O.Z.F a d) (O.Z.F a' d) ^ 2 ≤ (η * l) ^ 2 * dyadicScale η := fun hd ha ha' eq => by
    have b := dist_embed_le_sqrt_sum O.Z (O.extendedGroupLaw h hG) h hd ha ha' (c := η * l)
      (mul_pos hEtaPos (by linarith)).le fun μ _ => (eq μ).trans_le <| by
      by_cases hw : μ ∈ joinShiftedUnit η l
      · rw [window_indicator_of_mem hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (by linarith [hw.1])]
        linarith [hw.2, mul_pos hEtaPos (by linarith : (0 : ℝ) < l),
          show upperWindow η l - lo η l = 3 * η * l / 4 by simp only [upperWindow, lo]; ring]
      · simp [window_indicator_of_not_mem hw]
    simpa [mul_pow, Real.sq_sqrt hDyadicScaleNonneg] using pow_le_pow_left₀ dist_nonneg b 2
  have hd := pencil_companion_independent (generator_forms_independent (1 : LinearGroup p j)) (s : OnePoint (ZMod p))
  rw [rat_indicator_eq_pencil_box (O := O) hγ 1 (zeroOneInfinity2 p) (fun μ _ => (pa μ).1) (s : OnePoint (ZMod p))]
  have hGammaEstimate := dist_sq_box_independent_weights O.Z hd (scaled_weight_excess_admissible hγ (zeroOneInfinity2 p).card) (support_identity_weight_admissible hγ)
    (hγ.add hγ) hγ
  refine (le_of_eq hGammaEstimate).trans
    ((add_le_add (bound (hd.ne_zero 0) (scaled_weight_excess_admissible hγ _) (hγ.add hγ) fun μ => ?_)
      (bound (hd.ne_zero 1) (support_identity_weight_admissible hγ) hγ fun μ => ?_)).trans (le_of_eq (by ring)))
  · rw [(pa μ).2.1, Pi.add_apply, NNReal.coe_add, e μ, card_zeroOneInfinity, ← abs_neg]
    congr 1
    push_cast
    ring
  · rw [(pa μ).2.2, e μ]
    congr 1
    push_cast
    ring

theorem window_lift_finite_slope_estimate (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • windowIndicator η l) q) (s : ZMod p) :
    let y : LevelFunction W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (supportFiberLimit p (threePoints p)
        (threePointFun (q (firstStandardForm p j)) (q (fun ω => firstStandardForm p j ω + secondStandardForm p j ω) ⊞₂ y (secondStandardForm p j)) (q (secondStandardForm p j))) (embed2 p s))
      ((q (firstStandardForm p j) ⊞₂ q (secondStandardForm p j)) ⊞₂ scaledShiftFamily q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * dyadicScale η := by
  intro y
  have hγ : isAdmissibleWeight p ((lo η l).toNNReal • windowIndicator η l) := (window_indicator_admissible η l).smul _
  obtain ⟨m₁, g₁⟩ := lift_middle_shift_limit h hG hq (s := embed2 p (s : OnePoint (ZMod p))) (Or.inr ⟨_, rfl⟩)
  obtain ⟨m₂, g₂⟩ := finite_slope_sum_growth_and_graph h hG hq s
  rw [← O.graphSubgroup_dist h hG m₁ m₂, g₁, g₂, pencilSupportLimit_eq_ratIndicator]
  have T := ProjectiveGram.eq_zero_of_zsmul_eq_zero O h hG 1
  rw [T.dist_box_eq_of_compatible (rat_indicator_orthogonal_to_pair (O := O) h hG hγ 1 (zeroOneInfinity2 p) s) (T.orthogonal_to_both_box
    (weighted_form_orthogonal_to_pair O h hG 1 (hγ.add hγ) (generator_pencil_ne_zero 1 (s : OnePoint (ZMod p))))
    (weighted_form_orthogonal_to_pair O h hG 1 hγ (generator_pencil_ne_zero 1 OnePoint.infty)))]
  exact dist_rat_indicator_le h hG s

end AuxiliaryTheory.CoordinateModels.WindowEstimates
