/- Reading edition
Establishes monotonicity, vanishing, uniform bounds, and measurability for the step
majorant, proving it forms a decreasing profile tuple that is index-independent and
bounded below outside the high-frequency set.
-/

module
public import P.Zeta.P.PeakWindowRampProfileDefinitions
public import P.Zeta.W.WeightTableLayerDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ModifiedWeightProfile

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.LayerDecomposition

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem exp_grid_bounds_of_ceil_log2 (hh : 0 < h) (hη : 0 < η) {μ : ℝ} (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  have hMuDivHPos : 0 < μ / h := div_pos hμ hh
  set x := Real.log (μ / h) / η with hx
  constructor
  · have h1 : (((⌈x⌉ - 1 : ℤ) : ℝ)) < x := by
      push_cast; linarith [Int.ceil_lt_add_one x]
    have h2 : (((⌈x⌉ - 1 : ℤ) : ℝ)) * η < Real.log (μ / h) := by
      rw [hx] at h1; exact (lt_div_iff₀ hη).mp h1
    have h3 : Real.exp ((((⌈x⌉ - 1 : ℤ) : ℝ)) * η) < μ / h :=
      calc Real.exp ((((⌈x⌉ - 1 : ℤ) : ℝ)) * η) < Real.exp (Real.log (μ / h)) :=
          Real.exp_lt_exp.mpr h2
        _ = μ / h := Real.exp_log hMuDivHPos
    rw [lt_div_iff₀ hh, mul_comm] at h3
    exact h3
  · have h1 : x ≤ (((⌈x⌉ - 1 : ℤ) : ℝ)) + 1 := by push_cast; linarith [Int.le_ceil x]
    have h2 : Real.log (μ / h) ≤ ((((⌈x⌉ - 1 : ℤ) : ℝ)) + 1) * η := by
      rw [hx] at h1; exact (div_le_iff₀ hη).mp h1
    have h3 : μ / h ≤ Real.exp (((((⌈x⌉ - 1 : ℤ) : ℝ)) + 1) * η) :=
      calc μ / h = Real.exp (Real.log (μ / h)) := (Real.exp_log hMuDivHPos).symm
        _ ≤ _ := Real.exp_le_exp.mpr h2
    rw [div_le_iff₀ hh, mul_comm] at h3
    exact h3

theorem not_central_band_of_low_freq (hN : ParameterSet h η β r k₀) {k : ℤ} {μ : ℝ}
    (hk : h * Real.exp (k * η) < μ)
    (hμ : μ ∉ highRange (scaledHeight2 h)) : ¬ isPeakWindow h η β k := by
  rintro ⟨h1, -⟩
  simp only [highRange, Set.mem_ofPred_eq, not_le] at hμ
  have hh := hN.h_pos
  have hβ := hN.beta_le_one_twentieth
  unfold scaledHeight2 at h1 hμ
  norm_num at hμ
  nlinarith

theorem segment_value_mono (hN : ParameterSet h η β r k₀) {l : ℕ} (hl : l ≤ segmentDegree β r) {μ b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) :
    rampProfileValue h β r b₁ (r * b₁) l μ ≤ rampProfileValue h β r b₂ (r * b₂) l μ := by
  have ha : 0 < scaledHeight2 h := by unfold scaledHeight2; linarith [hN.h_pos]
  have hρ : (0 : ℝ) < shiftedLevelCount β r := by
    have := hN.one_le_r; unfold shiftedLevelCount; positivity
  unfold rampProfileValue
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hab : scaledHeight2 h * b₁ ≤ scaledHeight2 h * b₂ := mul_le_mul_of_nonneg_left hb ha.le
  have hm1 : min (scaledHeight2 h * b₁) μ ≤ min (scaledHeight2 h * b₂) μ := min_le_min_right _ hab
  have hMinSubLe : min (scaledHeight2 h * b₂) μ ≤ min (scaledHeight2 h * b₁) μ + (scaledHeight2 h * b₂ - scaledHeight2 h * b₁) := by
    rcases le_total (scaledHeight2 h * b₁) μ with h' | h'
    · rw [min_eq_left h']; linarith [min_le_left (scaledHeight2 h * b₂) μ]
    · rw [min_eq_right h']; linarith [min_le_right (scaledHeight2 h * b₂) μ]
  have hg : |max 0 (6 * min (scaledHeight2 h * b₂) μ - 3 * scaledHeight2 h * b₂ - 2 * μ) -
      max 0 (6 * min (scaledHeight2 h * b₁) μ - 3 * scaledHeight2 h * b₁ - 2 * μ)| ≤
        3 * (scaledHeight2 h * b₂ - scaledHeight2 h * b₁) := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
    rw [abs_le]; constructor <;> linarith
  have hl' : (l : ℝ) ≤ segmentDegree β r := by exact_mod_cast hl
  have hs : |(segmentDegree β r : ℝ) / 2 - l| ≤ segmentDegree β r / 2 := by
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hp : -(3 * (scaledHeight2 h * b₂ - scaledHeight2 h * b₁) * ((segmentDegree β r : ℝ) / 2)) ≤
      (max 0 (6 * min (scaledHeight2 h * b₂) μ - 3 * scaledHeight2 h * b₂ - 2 * μ) -
        max 0 (6 * min (scaledHeight2 h * b₁) μ - 3 * scaledHeight2 h * b₁ - 2 * μ)) *
        ((segmentDegree β r : ℝ) / 2 - l) := by
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul, neg_le_neg_iff]
    exact mul_le_mul hg hs (abs_nonneg _) (by linarith)
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hδ : 0 ≤ 3 * scaledHeight2 h * r * (b₂ - b₁) :=
    mul_nonneg (mul_nonneg (by linarith) hr) (by linarith)
  nlinarith

theorem segment_value_le_one (hN : ParameterSet h η β r k₀) {l : ℕ} (hl : l ≤ segmentDegree β r) {μ b : ℝ} (hμ : 0 ≤ μ)
    (hNonneg6 : 0 ≤ b) (hb1 : b ≤ 1) : rampProfileValue h β r b (r * b) l μ ≤ 1 := by
  have ha : 0 < scaledHeight2 h := by unfold scaledHeight2; linarith [hN.h_pos]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hρ : ((shiftedLevelCount β r : ℕ) : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
  have hw : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hRhoSign : (0 : ℝ) < shiftedLevelCount β r := by rw [hρ]; positivity
  unfold rampProfileValue
  rw [div_le_one (by positivity)]
  have hg0 : 0 ≤ max 0 (6 * min (scaledHeight2 h * b) μ - 3 * scaledHeight2 h * b - 2 * μ) := le_max_left _ _
  have hg : max 0 (6 * min (scaledHeight2 h * b) μ - 3 * scaledHeight2 h * b - 2 * μ) ≤ 3 * scaledHeight2 h * b := by
    apply max_le (by positivity)
    linarith [min_le_left (scaledHeight2 h * b) μ]
  have hl' : (l : ℝ) ≤ segmentDegree β r := by exact_mod_cast hl
  have hs : (segmentDegree β r : ℝ) / 2 - l ≤ segmentDegree β r / 2 := by
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hp : max 0 (6 * min (scaledHeight2 h * b) μ - 3 * scaledHeight2 h * b - 2 * μ) * ((segmentDegree β r : ℝ) / 2 - l) ≤
      3 * scaledHeight2 h * b * ((segmentDegree β r : ℝ) / 2) := by
    calc _ ≤ max 0 (6 * min (scaledHeight2 h * b) μ - 3 * scaledHeight2 h * b - 2 * μ) * ((segmentDegree β r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hs hg0
      _ ≤ _ := mul_le_mul_of_nonneg_right hg (by positivity)
  rw [hρ]
  have h1 : scaledHeight2 h * b * ((r : ℝ) + segmentDegree β r) ≤ scaledHeight2 h * ((r : ℝ) + segmentDegree β r) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  nlinarith

theorem roundingExcess_le_one (i j : ℕ) (k : ℤ) : DefectVanishesOn.extendedProfile3 r η k₀ i j k ≤ 1 := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  all_goals simp

theorem rounding_excess_antitone_step2 (i j : ℕ) (k : ℤ) :
    DefectVanishesOn.extendedProfile3 r η k₀ i (j + 1) k ≤ DefectVanishesOn.extendedProfile3 r η k₀ i j k := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  split_ifs
  · apply Real.toNNReal_le_toNNReal
    have : ((i : ℝ) + j) / r ≤ ((i : ℝ) + (j + 1 : ℕ)) / r :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg _)
    linarith
  all_goals first | exact le_rfl | exact zero_le | (exfalso; omega)

theorem rounding_excess_eq_zero_of_ge2 {i j : ℕ} (hr : 1 ≤ r) (hj : r ≤ j) (k : ℤ) :
    DefectVanishesOn.extendedProfile3 r η k₀ i j k = 0 := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  split_ifs
  · rw [Real.toNNReal_eq_zero]
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have : (1 : ℝ) ≤ ((i : ℝ) + j) / r := by
      rw [le_div_iff₀ hr0]
      have : (r : ℝ) ≤ j := by exact_mod_cast hj
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    linarith
  all_goals first | rfl | (exfalso; omega)

theorem weight_at_antitone_step (hN : ParameterSet h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ segmentDegree β r) (j : ℕ)
    (k : ℤ) : extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l (j + 1) k ≤
      extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l j k := by
  unfold extendedSegmentWeights
  split_ifs
  · unfold rampGridProfile
    apply Real.toNNReal_le_toNNReal
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    exact segment_value_mono hN hl (NNReal.coe_le_coe.mpr (rounding_excess_antitone_step2 i j k))
  all_goals first | exact le_rfl | exact zero_le | (exfalso; omega)

theorem weight_at_le_bound (hN : ParameterSet h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ segmentDegree β r) (j : ℕ)
    (k : ℤ) :
    extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l j k ≤
      1 + Real.toNNReal ((2 - 4 / 5 * β) * segmentDegree β r / (3 * shiftedLevelCount β r)) := by
  unfold extendedSegmentWeights
  split_ifs
  · unfold rampGridProfile
    refine le_trans ?_ le_self_add
    rw [Real.toNNReal_le_one]
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    exact segment_value_le_one hN hl (by unfold gridRightEndpoint; exact (mul_pos hN.h_pos (Real.exp_pos _)).le)
      (NNReal.coe_nonneg _) (by exact_mod_cast roundingExcess_le_one i j k)
  · exact le_add_self
  all_goals exact zero_le

theorem weight_at_eq_zero_of_ge (hN : ParameterSet h η β r k₀) (i l : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l j k = 0 := by
  unfold extendedSegmentWeights
  split_ifs
  · unfold rampGridProfile
    simp only [rounding_excess_eq_zero_of_ge2 hN.one_le_r hj, mul_zero, NNReal.coe_zero, Real.toNNReal_eq_zero]
    have hμ : 0 < gridRightEndpoint h η k := mul_pos hN.h_pos (Real.exp_pos _)
    unfold rampProfileValue
    simp only [mul_zero, min_eq_left hμ.le]
    rw [max_eq_left (by linarith : 0 - 0 - 2 * gridRightEndpoint h η k ≤ 0)]
    simp
  all_goals first | rfl | (exfalso; omega)

theorem measurable_to_bounded_step (P : WeightSystem) (j : ℕ) : Measurable (P.toBoundedStep h η j) := by
  unfold WeightSystem.toBoundedStep
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil

theorem to_bounded_step_le {P : WeightSystem} {B : ℝ≥0} (hP : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.toBoundedStep h η j μ ≤ B := by
  unfold WeightSystem.toBoundedStep
  split_ifs
  · exact hP _ _
  · exact zero_le

theorem to_bounded_step_antitone_step {P : WeightSystem} (hP : ∀ j k, P (j + 1) k ≤ P j k) (j : ℕ) (μ : ℝ) :
    P.toBoundedStep h η (j + 1) μ ≤ P.toBoundedStep h η j μ := by
  unfold WeightSystem.toBoundedStep
  split_ifs
  · exact hP _ _
  · exact le_rfl

theorem to_bounded_step_eq_zero_of_row_zero {P : WeightSystem} {j : ℕ} (hP : ∀ k, P j k = 0) : P.toBoundedStep h η j = 0 := by
  funext μ
  unfold WeightSystem.toBoundedStep
  split_ifs
  · exact hP _
  · rfl

theorem majorant_profile_is_decreasing (hN : ParameterSet h η β r k₀) {n : ℕ} (hrn : r ≤ n) (i : ℕ) :
    ProjectiveLineShells.IsDecreasingTable (r := segmentDegree β r) n fun l j μ => (Real.toNNReal (3 * scaledHeight2 h * shiftedLevelCount β r) * (extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l).toBoundedStep h η j μ +
        (if j < r then (shellInterval h η k₀).indicator (fun _ => Real.toNNReal (30 * scaledHeight2 h * shiftedLevelCount β r * η)) μ else 0)) := by
  intro l
  have hl : (l : ℕ) ≤ segmentDegree β r := Nat.lt_succ_iff.mp l.is_lt
  have hMeasSet : MeasurableSet (shellInterval h η k₀) :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  refine ⟨fun j => ?_, ⟨Real.toNNReal (3 * scaledHeight2 h * shiftedLevelCount β r) *
      (1 + Real.toNNReal ((2 - 4 / 5 * β) * segmentDegree β r / (3 * shiftedLevelCount β r))) +
      Real.toNNReal (30 * scaledHeight2 h * shiftedLevelCount β r * η), fun j μ => ?_⟩, fun j μ => ?_, fun m hm => ?_⟩
  · refine (measurable_const.mul (measurable_to_bounded_step _ j)).add ?_
    by_cases hj : j < r
    · simp only [hj, ↓reduceIte]
      exact measurable_const.indicator hMeasSet
    · simp only [hj, ↓reduceIte]
      exact measurable_const
  · refine add_le_add (mul_le_mul_of_nonneg_left
      (to_bounded_step_le (fun j k => weight_at_le_bound hN i hl j k) j μ) zero_le) ?_
    split_ifs
    · exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le)
    · exact zero_le
  · refine add_le_add (mul_le_mul_of_nonneg_left
      (to_bounded_step_antitone_step (fun j k => weight_at_antitone_step hN i hl j k) j μ) zero_le) ?_
    split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  · funext μ
    have hm' : r ≤ m := hrn.trans hm
    simp [to_bounded_step_eq_zero_of_row_zero (fun k => weight_at_eq_zero_of_ge hN i l hm' k), Nat.not_lt.mpr hm']

theorem majorant_eq_zero_index_off_high (hN : ParameterSet h η β r k₀) (i : ℕ) (l : Fin (segmentDegree β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∉ highRange (scaledHeight2 h)) : (Real.toNNReal (3 * scaledHeight2 h * shiftedLevelCount β r) * (extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l).toBoundedStep h η j μ +
        (if j < r then (shellInterval h η k₀).indicator (fun _ => Real.toNNReal (30 * scaledHeight2 h * shiftedLevelCount β r * η)) μ else 0)) = (Real.toNNReal (3 * scaledHeight2 h * shiftedLevelCount β r) * (extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) (0 : Fin (segmentDegree β r + 1))).toBoundedStep h η j μ +
        (if j < r then (shellInterval h η k₀).indicator (fun _ => Real.toNNReal (30 * scaledHeight2 h * shiftedLevelCount β r * η)) μ else 0)) := by
  have hst : (extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l).toBoundedStep h η j μ =
      (extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) ((0 : Fin (segmentDegree β r + 1)) : ℕ)).toBoundedStep h η j μ := by
    unfold WeightSystem.toBoundedStep
    split_ifs with h0
    · have hni := not_central_band_of_low_freq hN (exp_grid_bounds_of_ceil_log2 hN.h_pos hN.etaPos h0).1 hμ
      unfold extendedSegmentWeights
      simp only [hni, ↓reduceIte]
    · rfl
  rw [hst]

theorem affine_le_majorant_off_high (hN : ParameterSet h η β r k₀) (i j : ℕ) {μ : ℝ} (hμ : μ ∉ highRange (scaledHeight2 h)) (hj : j < r)
    (hc : (extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i)).toBoundedStep h η 0 μ ≠ 0) :
    3 * scaledHeight2 h * ((2 * r : ℝ) + segmentDegree β r / 2) + μ * segmentDegree β r / 2 ≤
      (((Real.toNNReal (3 * scaledHeight2 h * shiftedLevelCount β r) * (extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) (0 : Fin (segmentDegree β r + 1))).toBoundedStep h η j μ +
        (if j < r then (shellInterval h η k₀).indicator (fun _ => Real.toNNReal (30 * scaledHeight2 h * shiftedLevelCount β r * η)) μ else 0)) : ℝ≥0) : ℝ) := by
  have hh := hN.h_pos
  have hβ := hN.beta_le_one_twentieth
  have hNPos := hN.betaPos
  have hμ0 : 0 < μ := by
    by_contra h0
    apply hc
    unfold WeightSystem.toBoundedStep
    simp only [h0, ↓reduceIte]
  obtain ⟨hlo, hhi⟩ := exp_grid_bounds_of_ceil_log2 hh hN.etaPos hμ0
  have hni := not_central_band_of_low_freq hN hlo hμ
  have hw : InLowerRange η k₀ (⌈Real.log (μ / h) / η⌉ - 1) := by
    by_contra hw
    apply hc
    unfold WeightSystem.toBoundedStep
    simp only [hμ0, ↓reduceIte]
    unfold extendedScaledWeights
    simp only [hni, hw, ↓reduceIte]
  have hmem : μ ∈ shellInterval h η k₀ := by
    obtain ⟨hwLeft, hwRight⟩ := hw
    refine ⟨lt_of_le_of_lt ?_ hlo, hhi.trans ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hwLeft) hN.etaPos.le)) hh.le
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right ?_ hN.etaPos.le)) hh.le
      have := Int.add_one_le_iff.mpr hwRight
      exact_mod_cast this
  have hst :
      (extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) ((0 : Fin (segmentDegree β r + 1)) : ℕ)).toBoundedStep h η j μ =
      Real.toNNReal ((2 - 4 / 5 * β) * segmentDegree β r / (3 * shiftedLevelCount β r)) := by
    unfold WeightSystem.toBoundedStep
    simp only [hμ0, ↓reduceIte]
    unfold extendedSegmentWeights
    simp only [hni, hw, hj, ↓reduceIte]
  rw [hst, Set.indicator_of_mem hmem]
  simp only [hj, ↓reduceIte]
  have ha : 0 < scaledHeight2 h := by unfold scaledHeight2; linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hw0 : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hRhoSign : (0 : ℝ) < shiftedLevelCount β r := by unfold shiftedLevelCount; push_cast; positivity
  rw [NNReal.coe_add, NNReal.coe_mul,
    Real.coe_toNNReal _ (mul_pos (mul_pos (by norm_num) ha) hRhoSign).le,
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg (by linarith) hw0) (by positivity)),
    Real.coe_toNNReal _ (mul_pos (mul_pos (mul_pos (by norm_num) ha) hRhoSign) hN.etaPos).le]
  have e1 : 3 * scaledHeight2 h * (shiftedLevelCount β r : ℝ) * ((2 - 4 / 5 * β) * segmentDegree β r / (3 * shiftedLevelCount β r)) =
      scaledHeight2 h * (2 - 4 / 5 * β) * segmentDegree β r := by
    field_simp
  rw [e1]
  have hr' : (1200 : ℝ) * r ≤ segmentDegree β r := by
    have h1 : 60 * (r : ℝ) / β ≤ segmentDegree β r := Nat.le_ceil _
    have h2 : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hNPos]
      nlinarith
    linarith
  have hμ' : μ < 19 / 25 * scaledHeight2 h := by
    simp only [highRange, Set.mem_ofPred_eq, not_le] at hμ
    norm_num at hμ
    linarith
  have H1 : μ * segmentDegree β r ≤ 19 / 25 * scaledHeight2 h * segmentDegree β r := mul_le_mul_of_nonneg_right hμ'.le hw0
  have H2 : scaledHeight2 h * segmentDegree β r * β ≤ scaledHeight2 h * segmentDegree β r * (1 / 20) :=
    mul_le_mul_of_nonneg_left hβ (mul_nonneg ha.le hw0)
  have hMulRLe : scaledHeight2 h * (1200 * r) ≤ scaledHeight2 h * segmentDegree β r := mul_le_mul_of_nonneg_left hr' ha.le
  have hProdNonneg : 0 ≤ 30 * scaledHeight2 h * shiftedLevelCount β r * η :=
    (mul_pos (mul_pos (mul_pos (by norm_num) ha) hRhoSign) hN.etaPos).le
  have hMulRNonneg : 0 ≤ scaledHeight2 h * r := mul_nonneg ha.le (by linarith)
  nlinarith

end ZetaTheory.SieveParams.ModifiedWeightProfile
