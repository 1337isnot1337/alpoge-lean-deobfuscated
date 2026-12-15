/- Reading edition
Proves the ramp profile is monotone in its base value, bounded by one and vanishing at
zero, transfers these to grid profiles, and locates where rounding excess is nonzero
within the log-two index range.
-/

module

public import P.Zeta.O.OffPeakRampBounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound

open ZetaTheory.SieveParams

theorem rampProfileValue_mono {h β : ℝ} {r : ℕ} (hh : 0 < h) {b b' : ℝ} (hImageEq9 : b ≤ b') {l : ℕ}
    (hl : l ≤ segmentDegree β r) (μ : ℝ) :
    rampProfileValue h β r b (r * b) l μ ≤ rampProfileValue h β r b' (r * b') l μ := by
  have ha : 0 < scaledHeight2 h := by unfold scaledHeight2; positivity
  have hden : 0 ≤ 3 * scaledHeight2 h * (shiftedLevelCount β r : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) ha.le) (Nat.cast_nonneg _)
  unfold rampProfileValue
  apply div_le_div_of_nonneg_right _ hden
  have hl' : (l : ℝ) ≤ segmentDegree β r := by exact_mod_cast hl
  have hLNonneg12 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set a := scaledHeight2 h
  set r' := (segmentDegree β r : ℝ)
  have hd : 0 ≤ a * (b' - b) := mul_nonneg ha.le (by linarith)
  have hm1 : min (a * b) μ ≤ min (a * b') μ := min_le_min_right μ (by nlinarith)
  have hMinMulLe : min (a * b') μ ≤ min (a * b) μ + a * (b' - b) := by
    rcases le_total (a * b) μ with h1 | h1
    · rw [min_eq_left h1]
      have := min_le_left (a * b') μ
      linarith
    · rw [min_eq_right h1]
      have := min_le_right (a * b') μ
      linarith
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hT
  set T' := max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ) with hT'
  have hTPos4 : 0 ≤ T := le_max_left _ _
  have hTPrimeNonneg : 0 ≤ T' := le_max_left _ _
  have hg : 6 * min (a * b) μ - 3 * a * b - 2 * μ ≤ T := le_max_right _ _
  have hg' : 6 * min (a * b') μ - 3 * a * b' - 2 * μ ≤ T' := le_max_right _ _
  have hD1 : T' ≤ T + 3 * (a * (b' - b)) := by
    apply max_le (by linarith)
    nlinarith
  have hTLeTPrimeAdd : T ≤ T' + 3 * (a * (b' - b)) := by
    apply max_le (by linarith)
    nlinarith
  have key : -(3 * (a * (b' - b))) * r' ≤ 2 * ((T' - T) * (r' / 2 - l)) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) + (T' - T)) (by linarith : 0 ≤ r' - l),
      mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) - (T' - T)) hLNonneg12]
  have hSubLinearEq : 3 * a * ((r : ℝ) * b' + r' * b' / 2) - 3 * a * ((r : ℝ) * b + r' * b / 2) =
      3 * r * (a * (b' - b)) + 3 * (a * (b' - b)) * (r' / 2) := by ring
  nlinarith [mul_nonneg hr0 hd]

theorem rampProfileValue_le_one {h β : ℝ} {r : ℕ} (hh : 0 < h) (hr : 1 ≤ r) {b : ℝ} (hb1 : b ≤ 1)
    {l : ℕ} (hl : l ≤ segmentDegree β r) (μ : ℝ) : rampProfileValue h β r b (r * b) l μ ≤ 1 := by
  have ha : 0 < scaledHeight2 h := by unfold scaledHeight2; positivity
  have hρ : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hWeightNonneg9 : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hden : 0 < 3 * scaledHeight2 h * (shiftedLevelCount β r : ℝ) := by
    rw [hρ]
    exact mul_pos (mul_pos (by norm_num) ha) (by linarith)
  unfold rampProfileValue
  rw [div_le_one hden, hρ]
  have hl' : (l : ℝ) ≤ segmentDegree β r := by exact_mod_cast hl
  have hLNonneg12 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set a := scaledHeight2 h
  set r' := (segmentDegree β r : ℝ)
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hT
  have hTPos4 : 0 ≤ T := le_max_left _ _
  have hab : a * b ≤ a := by nlinarith
  have hTLeA : T ≤ a := by
    apply max_le ha.le
    have := min_le_left (a * b) μ
    have := min_le_right (a * b) μ
    linarith
  have h1 : T * (r' / 2 - l) ≤ a * (r' / 2) := by nlinarith
  have h2 : 3 * a * ((r : ℝ) * b + r' * b / 2) ≤ 3 * a * (r + r' / 2) := by nlinarith
  nlinarith

theorem segment_value_zero_zero2 {h β : ℝ} {r : ℕ} (l : ℕ) {μ : ℝ} (hμ : 0 < μ) : rampProfileValue h β r 0 0 l μ = 0 := by
  unfold rampProfileValue
  have hm : max 0 (6 * min (scaledHeight2 h * 0) μ - 3 * scaledHeight2 h * 0 - 2 * μ) = 0 := by
    rw [mul_zero, min_eq_left hμ.le]
    exact max_eq_left (by linarith)
  rw [hm]
  simp

theorem scaled_segment_weights_apply {h η β : ℝ} {r : ℕ} (ω : WeightSystem) (l j : ℕ) (k : ℤ) :
    rampGridProfile h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k =
      (rampProfileValue h β r (ω j k) (r * ω j k) l (gridRightEndpoint h η k)).toNNReal := by
  simp [rampGridProfile]

theorem rampGridProfile_eq_zero {h η β : ℝ} {r : ℕ} (hh : 0 < h) {ω : WeightSystem} {l j : ℕ} {k : ℤ} (h0 : ω j k = 0) :
    rampGridProfile h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k = 0 := by
  rw [scaled_segment_weights_apply, h0]
  have hμ : 0 < gridRightEndpoint h η k := by unfold gridRightEndpoint; positivity
  simp only [NNReal.coe_zero, mul_zero]
  rw [segment_value_zero_zero2 l hμ]
  simp

theorem rampGridProfile_le_one {h η β : ℝ} {r : ℕ} (hh : 0 < h) (hr : 1 ≤ r) {ω : WeightSystem} {l j : ℕ} {k : ℤ}
    (hl : l ≤ segmentDegree β r) (h1 : ω j k ≤ 1) :
    rampGridProfile h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k ≤ 1 := by
  rw [scaled_segment_weights_apply, Real.toNNReal_le_one]
  exact rampProfileValue_le_one hh hr (by exact_mod_cast h1) hl _

theorem rampGridProfile_succ_le {h η β : ℝ} {r : ℕ} (hh : 0 < h) {ω : WeightSystem} {l j : ℕ} {k : ℤ}
    (hl : l ≤ segmentDegree β r) (hs : ω (j + 1) k ≤ ω j k) :
    rampGridProfile h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l (j + 1) k ≤
      rampGridProfile h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k := by
  rw [scaled_segment_weights_apply, scaled_segment_weights_apply]
  exact Real.toNNReal_le_toNNReal
    (rampProfileValue_mono hh (by exact_mod_cast hs) hl _)

theorem roundingExcess_le_one (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : DefectVanishesOn.extendedProfile3 r η k₀ i j k ≤ 1 := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  all_goals simp

theorem rounding_excess_succ_le (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) :
    DefectVanishesOn.extendedProfile3 r η k₀ i (j + 1) k ≤ DefectVanishesOn.extendedProfile3 r η k₀ i j k := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  split_ifs with h1 h2 h3 h4
  · apply Real.toNNReal_le_toNNReal
    have : ((i : ℝ) + j) / r ≤ ((i : ℝ) + (j + 1 : ℕ)) / r :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg r)
    linarith
  all_goals first | exact le_rfl | exact bot_le | (exfalso; omega)

theorem rounding_excess_eq_zero_of_ge3 {r : ℕ} (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    DefectVanishesOn.extendedProfile3 r η k₀ i j k = 0 := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  split_ifs with h1 h2 h3
  · apply Real.toNNReal_of_nonpos
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have : (1 : ℝ) ≤ ((i : ℝ) + j) / r := by
      rw [le_div_iff₀ hr0, one_mul]
      have : (r : ℝ) ≤ j := by exact_mod_cast hj
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    linarith
  all_goals first | rfl | (exfalso; omega)

theorem logTwoIndex_pos {η : ℝ} (hη : 0 < η) : 0 < logTwoIndex η := by
  unfold logTwoIndex
  exact Int.ceil_pos.2 (div_pos (Real.log_pos (by norm_num)) hη)

theorem range_of_roundingExcess_ne_zero {r : ℕ} {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) {i j : ℕ} {k : ℤ}
    (hNonzero : DefectVanishesOn.extendedProfile3 r η k₀ i j k ≠ 0) : k₀ ≤ k ∧ k < logTwoIndex η := by
  unfold DefectVanishesOn.extendedProfile3 at hNonzero
  split_ifs at hNonzero with h1 h2 h3
  · exact ⟨hk₀.trans h1.1, h1.2⟩
  · exact ⟨h2.1, h2.2.trans (logTwoIndex_pos hη)⟩
  · exact absurd rfl hNonzero
  · exact absurd rfl hNonzero

theorem wide_stepFamily_withinBounds {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η)
    (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) {stepFamily : Φ × Fin (r + 1) → WeightSystem}
    (coeff_bound : ∀ α j k, (stepFamily α j k : ℝ) ≤ r * ((stepFamily α j k : ℝ) - stepFamily α (j + 1) k))
    (hle : ∀ α j k, stepFamily α j k ≤ DefectVanishesOn.extendedProfile3 r η k₀ α.2 j k) (x : GridParameters Φ β r) :
    (liftedStepFamily (β := β) h η stepFamily x).withinBounds r k₀ (logTwoIndex η) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : (x.2 : ℕ) ≤ segmentDegree β r := Nat.lt_succ_iff.1 x.2.isLt
  have hs : ∀ j k, stepFamily x.1 (j + 1) k ≤ stepFamily x.1 j k := by
    intro j k
    have h1 := coeff_bound x.1 j k
    have h2 : (0 : ℝ) ≤ stepFamily x.1 j k := NNReal.coe_nonneg _
    have h3 : ((stepFamily x.1 (j + 1) k : ℝ≥0) : ℝ) ≤ stepFamily x.1 j k := by
      by_contra hc
      have hc' := not_le.1 hc
      nlinarith
    exact_mod_cast h3
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_,
    fun j k hNonzero => ?_⟩
  · exact rampGridProfile_succ_le hh hl (hs j k)
  · exact rampGridProfile_le_one hh hr hl ((hle _ _ _).trans (roundingExcess_le_one _ _ _ _ _ _))
  · apply rampGridProfile_eq_zero hh
    exact le_antisymm ((hle _ _ _).trans (rounding_excess_eq_zero_of_ge3 hr η k₀ _ hj k).le) bot_le
  · have h0 : stepFamily x.1 j k ≠ 0 := fun h0 => hNonzero (rampGridProfile_eq_zero hh h0)
    have h1 : DefectVanishesOn.extendedProfile3 r η k₀ x.1.2 j k ≠ 0 := fun h1 =>
      h0 (le_antisymm (h1 ▸ hle _ _ _) bot_le)
    exact range_of_roundingExcess_ne_zero hη hk₀ h1

theorem excessWeightFamily_le {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) (x : GridParameters Φ β r) :
    (excessWeightFamily (β := β) h η k₀ x).withinBounds r k₀ (logTwoIndex η) := by
  have hl : (x.2 : ℕ) ≤ segmentDegree β r := Nat.lt_succ_iff.1 x.2.isLt
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_,
    fun j k hNonzero => ?_⟩
  · by_cases hI : isPeakWindow h η β k
    · simp only [excessWeightFamily, extendedSegmentWeights, hI, ↓reduceIte]
      exact rampGridProfile_succ_le hh hl (rounding_excess_succ_le _ _ _ _ _ _)
    · simp only [excessWeightFamily, extendedSegmentWeights, hI, ↓reduceIte]
      split_ifs <;> first | exact le_rfl | exact bot_le | (exfalso; omega)
  · simp only [excessWeightFamily, extendedSegmentWeights]
    split_ifs with hI hW hj
    · exact rampGridProfile_le_one hh hr hl (roundingExcess_le_one _ _ _ _ _ _)
    · rw [Real.toNNReal_le_one]
      have hρ : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have hWeightNonneg9 : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
      rw [div_le_one (by rw [hρ]; linarith), hρ]
      nlinarith [mul_nonneg hβ.le hWeightNonneg9]
    all_goals simp
  · simp only [excessWeightFamily, extendedSegmentWeights]
    split_ifs with hI hW hj'
    · exact rampGridProfile_eq_zero hh (rounding_excess_eq_zero_of_ge3 hr η k₀ _ hj k)
    all_goals first | rfl | (exfalso; omega)
  · simp only [excessWeightFamily, extendedSegmentWeights] at hNonzero
    split_ifs at hNonzero with hI hW
    · obtain ⟨-, hkTrans, hSecond⟩ := peak_window_props hh hη hβ' hI
      exact ⟨hk₀.trans hkTrans, hSecond⟩
    all_goals first | exact hW | exact absurd rfl hNonzero

end ZetaTheory.SieveParams.towerOutputBound
