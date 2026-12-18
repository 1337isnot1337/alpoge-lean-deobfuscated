/- Reading edition
Constructs interpolated level functions, proves a scaled window lifting property and
estimates truncation errors for energy weights used in projective generator sums.
-/

module

public import P.AuxiliaryBounds.P.PencilShiftGrowthAndNormIdentities
public import P.AuxiliaryBounds.W.WindowIndicatorQuadraticNorms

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

abbrev interpolateWithUp (G : DigitFamily W j) (G' : DigitFamily W (j + 1)) (α : ℝ≥0) : DigitFamily W (j + 1) :=
  fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem scaled_window_weight_bounds_and_formulas (h : WindowBounds p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ}
    (hk : 2 * Real.exp (logWindowWidth η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * windowWeight η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (scaledWeightSubId k γ μ : ℝ) = (k * α * lo η l - μ) * windowWeight η l μ ∧
      (supportRestrictedId γ μ : ℝ) = μ * windowWeight η l μ := by
  have hLower27 := lo_pos h
  by_cases hw : μ ∈ joinShiftedUnit η l
  · have hγ : (γ μ : ℝ) = lo η l * α := by rw [e, window_indicator_eq_one_of_mem hw, NNReal.coe_one, mul_one]
    have top : μ < lo η l * Real.exp (logWindowWidth η) := hi_eq_lo_mul_exp_dyadic_scale h ▸ hw.2
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      rw [hγ]; nlinarith [mul_le_mul_of_nonneg_left hk hLower27.le]
    obtain ⟨on, off⟩ := weight_formulas_of_two_mul_le (k := k)    (hLower27.trans hw.1) two
    rw [on, off, hγ, window_indicator_eq_one_of_mem hw, NNReal.coe_one]
    refine ⟨Or.inr ⟨hγ ▸ two, ?_⟩, by ring, by ring⟩
    nlinarith [hw.1, (NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  · have z : γ μ = 0 := by simpa [window_indicator_eq_zero_of_not_mem hw] using e μ
    simp [z, scaledWeightSubId, supportRestrictedId, window_indicator_eq_zero_of_not_mem hw]

private theorem abs_normalized_window_error_le (h : WindowBounds p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * windowWeight η l μ| ≤ η / k * windowWeight η l μ := by
  by_cases hw : μ ∈ joinShiftedUnit η l
  · rw [window_indicator_eq_one_of_mem hw, NNReal.coe_one, mul_one, mul_one]
    have hLower27 := lo_pos h
    have up : μ ≤ (1 + η) * lo η l := by
      have := hw.2; simp only [hi2, lo] at this ⊢
      nlinarith [mul_nonneg (mul_nonneg (by linarith [h.one_le_l] : (0 : ℝ) ≤ l) h.hEtaPos.le)
        (by linarith [h.hComponent9] : (0 : ℝ) ≤ 1 - η)]
    have e : μ / (k * lo η l) - k⁻¹ = (μ / lo η l - 1) / k := by field_simp
    rw [e, abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [(one_le_div hLower27).2 hw.1.le, h.hEtaPos],
      by linarith [(div_le_iff₀ hLower27).2 up]⟩) hk.le
  · simp [window_indicator_eq_zero_of_not_mem hw]

private def thresholdedEnergy (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 :=
  {μ | 2 * μ ≤ k * (energy η l μ : ℝ)}.indicator (energy η l)
private theorem thresholded_energy_admissible (k : ℕ) : isAdmissibleWeight p (thresholdedEnergy η l k) :=
  (is_admissible_weight_energy η l).indicator3 (measurableSet_le (by fun_prop)
    (measurable_const.mul (measurable_coe_nnreal_real.comp (is_admissible_weight_energy (p := p) η l).1)))

private theorem thresholded_energy_bounds (h : WindowBounds p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (thresholdedEnergy η l k μ = 0 ∨ 2 * μ ≤ k * (thresholdedEnergy η l k μ : ℝ) ∧ (thresholdedEnergy η l k μ : ℝ) ≤ μ) ∧
      |(k * energy η l μ : ℝ) - k * thresholdedEnergy η l k μ| ≤ 2 * hi2 η l * windowWeight η l μ ∧
      |(scaledWeightSubId k (thresholdedEnergy η l k) μ : ℝ) - k * thresholdedEnergy η l k μ| ≤ hi2 η l * windowWeight η l μ ∧
      |(supportRestrictedId (thresholdedEnergy η l k) μ : ℝ) - 0| ≤ hi2 η l * windowWeight η l μ := by
  have hLower27 := lo_pos h
  have hProdNonneg25 : 0 ≤ hi2 η l * windowWeight η l μ := mul_nonneg (by rw [hi_eq_lo_mul_exp_dyadic_scale h]; positivity) (by simp)
  have hMemOfEnergyNeZero : energy η l μ ≠ 0 → μ ∈ joinShiftedUnit η l := fun hp => by
    have := lt_min_iff.1 (lt_of_not_ge fun le => hp (Real.toNNReal_eq_zero.2 le))
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  set S := {μ | 2 * μ ≤ k * (energy η l μ : ℝ)}
  by_cases hz : thresholdedEnergy η l k μ = 0
  · obtain ⟨on, off⟩ := both_weights_eq_zero_of_weight_eq_zero (k := k) hz
    refine ⟨Or.inl hz, ?_, by simp [on, hz, hProdNonneg25], by simp [off, hProdNonneg25]⟩
    rw [hz, NNReal.coe_zero, mul_zero, sub_zero]
    by_cases hp : energy η l μ = 0
    · simp [hp]; linarith
    have hc : μ ∉ S := fun hc => hp (by rw [← hz]; exact (Set.indicator_of_mem hc _).symm)
    rw [abs_of_nonneg (by positivity), window_indicator_eq_one_of_mem (hMemOfEnergyNeZero hp), NNReal.coe_one, mul_one]
    linarith [(hMemOfEnergyNeZero hp).2, not_le.1 (show ¬ 2 * μ ≤ k * (energy η l μ : ℝ) from hc)]
  have hc : μ ∈ S := by by_contra hc; exact hz (Set.indicator_of_notMem hc _)
  have e : thresholdedEnergy η l k μ = energy η l μ := Set.indicator_of_mem hc _
  have hw := hMemOfEnergyNeZero (e ▸ hz)
  have hMuPos : 0 < μ := hLower27.trans hw.1
  have hl : hi2 η l ≤ 2 * lo η l := by simp only [hi2, lo]; nlinarith [h.hEtaPos, h.hComponent9, h.one_le_l]
  have le : (energy η l μ : ℝ) ≤ μ := by
    rw [energy, Real.coe_toNNReal']
    exact max_le ((min_le_left _ _).trans (by linarith [hw.1])) hMuPos.le
  obtain ⟨on, off⟩ := weight_formulas_of_two_mul_le (k := k) hMuPos (e ▸ hc : 2 * μ ≤ k * (thresholdedEnergy η l k μ : ℝ))
  rw [window_indicator_eq_one_of_mem hw, NNReal.coe_one, mul_one, mul_one, on, off, e, sub_self, abs_zero,
    sub_sub_cancel_left, abs_neg, sub_zero, abs_of_pos hMuPos]
  exact ⟨Or.inr ⟨hc, le⟩, by linarith [hw.2], hw.2.le, hw.2.le⟩

variable [W.IsDense] {O : GrowthLiftData D η l G} (h : WindowBounds p η l) (hG : Good D η l j G)
include h hG
theorem lift_scaled_window_interpolation {G' : DigitFamily W (j + 1)} (hG' : O.Lift 1 (windowWeight η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • windowWeight η l) (interpolateWithUp G G' α) := by
  have hb := ((O.lift_up h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)
  rwa [mul_one, mul_one, tsub_add_cancel_of_le hα, _root_.smul_zero, zero_add] at hb

omit [W.IsDense] h hG in
private theorem rat_indicator_eq_box_of_weight_bounds {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (g : LinearGroup p j)
    (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    ratIndicator O γ g C s =
      O.Z.F (scaledWeightSubId C.card γ) (generatorPencil g s) ⊞₂ O.Z.F (supportRestrictedId γ) (generatorPencil g (companionPoint s)) :=
  O.Z.fibre_interp_pencil_line_eq_add (independent_survives g) hγ C e (ne_companion_point s)

theorem scaled_window_lift_fibre_interp {G' : DigitFamily W (j + 1)} (hG' : O.Lift 1 (windowWeight η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (logWindowWidth η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := generatorShiftedStep (fun E => c • interpolateWithUp G G' α E) (fun E => c • G.up (j + 1) E) g
    norm2 (fibreInterp p C x s) ^ 2 = C.card ^ 2 * norm2 (x s) ^ 2 -
      2 * C.card * α * lo η l * (hi2 η l - lo η l) + (hi2 η l ^ 2 - lo η l ^ 2) ∧
    dist (fibreInterp p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi2 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibreInterp p C x s)
        (generatorShiftedStep (interpolateWithUp G G' (α - (C.card : ℝ≥0)⁻¹)) (interpolateWithUp G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * logWindowWidth η) / C.card := by
  intro c x
  have hLower27 := lo_pos h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ hLower27.le
  have law := O.extendedGroupLaw h hG
  have d₀ := generator_pencil_ne_zero g s
  have d₁ := generator_pencil_ne_zero g (companionPoint s)
  have ind := linear_independent_pencil_line_companion (independent_survives g) s
  have hq : O.Lift c (c • α • windowWeight η l) fun E => c • interpolateWithUp G G' α E := by
    simpa using (lift_scaled_window_interpolation h hG hG' hα).smul h hG c
  set γ := c • α • windowWeight η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * windowWeight η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have weight3 := scaled_window_weight_bounds_and_formulas h hα hk eγ
  have hon := scaled_weight_sub_id_admissible hq.weight3 C.card
  have hoff := support_restricted_id_admissible hq.weight3
  have hWeight := rat_indicator_eq_box_of_weight_bounds (O := O) hq.weight3 g C (fun μ _ => (weight3 μ).1) s
  have hZeroOneEstimate := norm_sq_of_affine_window_weight O.Z law h d₁ hoff 0 1 fun μ _ => by rw [(weight3 μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_from_zero_lift_formula h hG hq, norm_sq_generator_shifted_step h hG hq, hWeight, normOf_box_sq, O.Z.gram_F_F_indep hon hoff ind, hZeroOneEstimate,
      norm_sq_of_affine_window_weight O.Z law h d₀ hon (C.card * α * lo η l) (-1) fun μ _ => by
        rw [(weight3 μ).2.1]; ring,
      norm_sq_of_affine_window_weight O.Z law h d₀ hq.weight3 (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [dist_fibre_interp_eq_dist_rat_indicator h hG hq, hWeight, ← box_zero (O.Z.F ((C.card : ℝ≥0) • γ) (generatorPencil g s)),
      ← embed_base_eq_zero O.Z d₁, dist_sq_box_eq_sum_of_linear_independent O.Z ind hon hoff (hq.weight3.smul _) admissible_zero, embed_base_eq_zero O.Z d₁,
      ← norm2, hZeroOneEstimate, dist_sq_of_affine_window_difference O.Z law h d₀ hon (hq.weight3.smul _) 0 (-1) fun μ _ => by
        simp [(weight3 μ).2.1, eγ]; ring]
    ring
  have hScaleNonneg : 0 ≤ logWindowWidth η := by linarith [h.dyadic_scale_le_eta.1, h.hEtaPos]
  have hOneLeCardMulAlpha : (1 : ℝ) ≤ C.card * α := by linarith [Real.add_one_le_exp (logWindowWidth η)]
  have hK6 : (0 : ℝ) < C.card := by nlinarith [(NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' hK6]
    exact hOneLeCardMulAlpha
  have hCardMulCNeZero : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]; exact (mul_pos hK6 hLower27).ne'
  have l₀ := lift_scaled_window_interpolation h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := lift_scaled_window_interpolation h hG hG' (inv.trans hα)
  obtain ⟨mem, inducedMap⟩ := fibre_interp_mem_closure_and_graph h hG hq g C s
  obtain ⟨mem', hSpec⟩ := shifted_step_lifts_growth_and_graph h hG l₀ l₁ g s
  have T := eq_zero_of_zsmul_eq_zero O h hG g
  rw [← (to_filtration_dist_add_gram h hG O.T ((growth_matching_closure_flat_and_closed h hG g).1.smul _ _ mem) (IsEventualGramLift.mem_growth_matching_closure mem')).1, O.T.transfer_smul2,
    ← GrowthLiftData.inducedMap, ← GrowthLiftData.inducedMap, inducedMap, hSpec, smul_box _ (ratIndicator O γ g C s), smul_smul,
    inv_mul_cancel₀ hCardMulCNeZero, hWeight, smul_box, ← O.Z.F_smul_weight hon _ d₀, ← O.Z.F_smul_weight hoff _ d₁,
    T.dist_box_eq_of_compatible (T.orthogonal_to_both_box (admissible_image_is_fiber_stable O h hG g (hon.smul _) d₀) (admissible_image_is_fiber_stable O h hG g (hoff.smul _) d₁))
      (T.orthogonal_to_both_box (admissible_image_is_fiber_stable O h hG g l₀.weight3 d₀) (admissible_image_is_fiber_stable O h hG g l₁.weight3 d₁))]
  have hEtaDivCardNonneg : 0 ≤ η / C.card := div_nonneg h.hEtaPos.le hK6.le
  have b₀ := dist_embed_le_sqrt_sum O.Z law h d₀ (hon.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.weight3 hEtaDivCardNonneg fun μ _ => by
    refine (abs_normalized_window_error_le h hK6 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv,
      NNReal.coe_natCast, hc, (weight3 μ).2.1]
    field_simp
    ring
  have b₁ := dist_embed_le_sqrt_sum O.Z law h d₁ (hoff.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.weight3 hEtaDivCardNonneg fun μ _ => by
    refine (abs_normalized_window_error_le h hK6 μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc,
      (weight3 μ).2.2]
    ring
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.hEtaPos.le (Real.sqrt_nonneg _)) hK6.le)).1 ?_
  rw [dist_sq_box_eq_sum_of_linear_independent O.Z ind (hon.smul _) (hoff.smul _) l₀.weight3 l₁.weight3]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2)
    (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hScaleNonneg, Real.sq_sqrt (by linarith)]
  ring

theorem energy_lift_fibre_interp {q : DigitFamily W (j + 1)} (hq : O.Lift (upperThreshold η l) (energy η l) q) (g : LinearGroup p j)
    (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := generatorShiftedStep q (fun E => upperThreshold η l • G.up (j + 1) E) g
    dist (fibreInterp p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(logWindowWidth η) := by
  intro Φ
  have law := O.extendedGroupLaw h hG
  have hψ' := thresholded_energy_admissible (p := p) (η := η) (l := l) C.card
  have hProdNonneg25 : 0 ≤ hi2 η l := by rw [hi_eq_lo_mul_exp_dyadic_scale h]; exact mul_nonneg (lo_pos h).le (Real.exp_pos _).le
  set F := fun (γ : ℝ → ℝ≥0) v => O.Z.F ((C.card : ℝ≥0) • γ) (generatorPencil g v)
  have swap : ∀ v, dist (F (energy η l) v) (F (thresholdedEnergy η l C.card) v) ≤ 2 * hi2 η l * √(logWindowWidth η) := fun v =>
    dist_embed_le_sqrt_sum O.Z law h (generator_pencil_ne_zero g v) (hq.weight3.smul _) (hψ'.smul _) (by linarith)
      fun μ hμ => by simpa using (thresholded_energy_bounds h C.card hμ).2.1
  have hIndicatorDistLe : dist (ratIndicator O (energy η l) g C s) (ratIndicator O (thresholdedEnergy η l C.card) g C s) ≤
      2 * hi2 η l * √(logWindowWidth η) := by
    refine (dist_fibre_interp_le_sum_dist C s).trans ?_
    rcases C.eq_empty_or_nonempty with rfl | ne
    · simp; nlinarith [Real.sqrt_nonneg (logWindowWidth η)]
    have hK6 : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (Finset.sum_le_sum fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hK6.ne'])
    have := swap v
    simp only [F] at this
    rw [O.Z.F_smul_weight hq.weight3 _ (generator_pencil_ne_zero g v), O.Z.F_smul_weight hψ' _ (generator_pencil_ne_zero g v),
      MetricCone.dist_smul_smul] at this
    rw [le_div_iff₀' hK6]; exact_mod_cast this
  have han : dist (ratIndicator O (thresholdedEnergy η l C.card) g C s) (F (thresholdedEnergy η l C.card) s) ≤
      hi2 η l * √(logWindowWidth η) + hi2 η l * √(logWindowWidth η) := by
    rw [rat_indicator_eq_box_of_weight_bounds hψ' g C (fun μ hμ => (thresholded_energy_bounds h C.card hμ).1) s, ← box_zero (F _ s),
      ← embed_base_eq_zero O.Z (generator_pencil_ne_zero g (companionPoint s))]
    refine (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ?_ ?_) <;>
      refine dist_embed_le_sqrt_sum O.Z law h (generator_pencil_ne_zero g _) ?_ ?_ hProdNonneg25 fun μ hμ => ?_
    exacts [scaled_weight_sub_id_admissible hψ' _, hψ'.smul _, by simpa using (thresholded_energy_bounds h C.card hμ).2.2.1,
      support_restricted_id_admissible hψ', admissible_zero, (thresholded_energy_bounds h C.card hμ).2.2.2]
  have hSixHiLeSevenL : 6 * hi2 η l ≤ 7 * l := by rw [hi2]; nlinarith [h.one_le_l, h.hComponent9]
  rw [dist_fibre_interp_eq_dist_rat_indicator h hG hq]
  refine (dist_triangle4 _ _ (F (thresholdedEnergy η l C.card) s) _).trans
    ((add_le_add_three hIndicatorDistLe han ((dist_comm _ _).trans_le (swap s))).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right hSixHiLeSevenL (Real.sqrt_nonneg (logWindowWidth η))]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Pigeonhole2
