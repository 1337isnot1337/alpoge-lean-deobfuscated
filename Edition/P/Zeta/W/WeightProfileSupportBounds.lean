/- Reading edition
Proves lifted, averaged, excess and unit monomial profiles stay within index bounds,
computes level sums of lifted profiles, identifies offset differences, gives a β/70
lower bound near the peak, and bounds the level fraction times the excess profile by
the averaged profile.
-/

module
public import P.Zeta.P.PeakWindowOffsetEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem withinBounds_liftedProfile (hN : ParameterSet h η β r k₀) {ω : WeightSystem} (hω : ω.withinBounds r k₀ (logTwoIndex η)) {l : ℕ} (hl : l ≤ segmentDegree β r) :
    (scaledSegmentWeights h η β r ω l).withinBounds r k₀ (logTwoIndex η) := by
  have hh := hN.h_pos
  have hr := hN.one_le_r
  have hz : ∀ j k, ω j k = 0 → scaledSegmentWeights h η β r ω l j k = 0 := fun j k h0 => by
    rw [RampProfileBounds.liftedProfile_apply, h0]
    exact RampProfileBounds.toNNReal_ramp_zero hh l k
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => hz j k (hω.2.2.1 j k hj),
    fun j k hNonzero => hω.2.2.2 j k fun h0 => hNonzero (hz j k h0)⟩
  · simp only [RampProfileBounds.liftedProfile_apply]
    exact RampProfileBounds.toNNReal_ramp_mono hh hr hl _ (hω.1 k hj)
  · rw [RampProfileBounds.liftedProfile_apply]
    exact RampProfileBounds.toNNReal_ramp_le_one hh hr l _ (hω.2.1 j k)

theorem withinBounds_weightAt_excess (hN : ParameterSet h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ segmentDegree β r) :
    (extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l).withinBounds r k₀ (logTwoIndex η) := by
  have hh := hN.h_pos
  have hr := hN.one_le_r
  have hω := RampProfileBounds.withinBounds_roundingExcess hN i
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · simp only [extendedSegmentWeights]
    by_cases h1 : isPeakWindow h η β k
    · simp only [ite_eq_left h1, RampProfileBounds.rampGridProfile_apply]
      exact RampProfileBounds.toNNReal_ramp_mono hh hr hl _ (hω.1 k hj)
    · by_cases h2 : InLowerRange η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j₂ < r
        · simp only [ite_eq_left h3, ite_eq_left (lt_of_le_of_lt hj h3), le_refl]
        · simp only [ite_eq_right h3, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, le_refl]
  · simp only [extendedSegmentWeights]
    by_cases h1 : isPeakWindow h η β k
    · simp only [ite_eq_left h1, RampProfileBounds.rampGridProfile_apply]
      exact RampProfileBounds.toNNReal_ramp_le_one hh hr l _ (hω.2.1 j k)
    · by_cases h2 : InLowerRange η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        split_ifs
        · exact RampProfileBounds.shellConstant_le_one hN
        · exact zero_le_one
      · simp only [ite_eq_right h1, ite_eq_right h2, zero_le_one]
  · simp only [extendedSegmentWeights]
    by_cases h1 : isPeakWindow h η β k
    · simp only [ite_eq_left h1, RampProfileBounds.rampGridProfile_apply, hω.2.2.1 j k hj]
      exact RampProfileBounds.toNNReal_ramp_zero hh l k
    · have hj' : ¬j < r := by omega
      simp only [ite_eq_right h1, ite_eq_right hj', ite_self]
  · simp only [extendedSegmentWeights] at hNonzero
    by_cases h1 : isPeakWindow h η β k
    · simp only [ite_eq_left h1, RampProfileBounds.rampGridProfile_apply] at hNonzero
      refine hω.2.2.2 j k fun h0 => hNonzero ?_
      rw [h0]
      exact RampProfileBounds.toNNReal_ramp_zero hh l k
    · by_cases h2 : InLowerRange η k₀ k
      · exact h2
      · simp only [ite_eq_right h1, ite_eq_right h2] at hNonzero
        exact absurd rfl hNonzero

theorem withinBounds_averagedWeight (hN : ParameterSet h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ segmentDegree β r) :
    (averagedWeightProfile h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l).withinBounds r k₀ (logTwoIndex η) := by
  have hω := RampProfileBounds.withinBounds_roundingExcess hN i
  have hρ : (0 : ℝ≥0) < shiftedLevelCount β r := by
    have := hN.one_le_r
    have h0 : 0 < shiftedLevelCount β r := by unfold shiftedLevelCount; omega
    exact_mod_cast h0
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · have hw := hω.1 k hj
    simp only [averagedWeightProfile, modifiedWeights, extendedScaledWeights]
    by_cases h1 : isPeakWindow h η β k
    · simp only [ite_eq_left h1]
      gcongr
    · by_cases h2 : InLowerRange η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j₂ < r
        · simp only [ite_eq_left h3, ite_eq_left (lt_of_le_of_lt hj h3), mul_one]
          gcongr
        · simp only [ite_eq_right h3, mul_zero, add_zero, zero_div, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero, zero_div, le_refl]
  · simp only [averagedWeightProfile, modifiedWeights, extendedScaledWeights]
    rw [div_le_one hρ]
    by_cases h1 : isPeakWindow h η β k
    · simp only [ite_eq_left h1]
      have hw := hω.2.1 j k
      calc _ ≤ ((segmentDegree β r - l : ℕ) : ℝ≥0) + r :=
            add_le_add (mul_le_of_le_one_right zero_le hw) (mul_le_of_le_one_right zero_le hw)
        _ ≤ shiftedLevelCount β r := by exact_mod_cast (by unfold shiftedLevelCount; omega : segmentDegree β r - l + r ≤ shiftedLevelCount β r)
    · by_cases h2 : InLowerRange η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j < r
        · simp only [ite_eq_left h3, mul_one]
          exact_mod_cast (by unfold shiftedLevelCount; omega : segmentDegree β r - l + (2 * r - j) ≤ shiftedLevelCount β r)
        · simp only [ite_eq_right h3, mul_zero, add_zero, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero, zero_le]
  · simp only [averagedWeightProfile, modifiedWeights, extendedScaledWeights]
    by_cases h1 : isPeakWindow h η β k
    · simp only [ite_eq_left h1, hω.2.2.1 j k hj, mul_zero, add_zero, zero_div]
    · have hj' : ¬j < r := by omega
      simp only [ite_eq_right h1, ite_eq_right hj', ite_self, mul_zero, add_zero, zero_div]
  · by_contra hc
    apply hNonzero
    have hz : DefectVanishesOn.extendedProfile3 r η k₀ i j k = 0 := by
      by_contra h0
      exact hc (hω.2.2.2 j k h0)
    have hW : ¬InLowerRange η k₀ k := hc
    simp only [averagedWeightProfile, modifiedWeights, extendedScaledWeights, hz, ite_eq_right hW, mul_zero, add_zero, zero_div, ite_self]

theorem withinBounds_unitMonomialSupport (hN : ParameterSet h η β r k₀) {l : ℕ} (hl : l ≤ segmentDegree β r) : (shiftedSegmentWeights h η β r l).withinBounds r k₀ (logTwoIndex η) := by
  have hh := hN.h_pos
  have hr := hN.one_le_r
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hθ := RampProfileBounds.segment_offset_nonneg hN
  refine ⟨fun k ν₁ ν₂ hν => ?_, fun ν k => ?_, fun ν k hν => ?_, fun ν k hNonzero => ?_⟩
  · simp only [shiftedSegmentWeights]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (ν₁ : ℝ) ≤ ν₂ := by exact_mod_cast hν
      have hb : max 0 (1 - (ν₂ : ℝ) / r) ≤ max 0 (1 - (ν₁ : ℝ) / r) := max_le_max le_rfl (by gcongr)
      linarith [RampProfileBounds.segment_value_mono2 hh hr hl (gridRightEndpoint h η k) hb]
    · exact le_rfl
  · simp only [shiftedSegmentWeights]
    split_ifs
    · have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
        max_le zero_le_one (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ν) hr0.le])
      calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
            (by linarith [RampProfileBounds.segment_value_le_one2 (β := β) hh hr l (gridRightEndpoint h η k) (le_max_left 0 _) hb1])
        _ = 1 := Real.toNNReal_one
    · exact zero_le_one
  · simp only [shiftedSegmentWeights]
    split_ifs
    · have hb : max 0 (1 - (ν : ℝ) / r) = 0 :=
        max_eq_left (by rw [sub_nonpos, one_le_div hr0]; exact_mod_cast hν)
      rw [hb, mul_zero, RampProfileBounds.rampProfileValue_zero l (RampProfileBounds.upperEdge_pos hh k), Real.toNNReal_eq_zero]
      linarith
    · rfl
  · simp only [shiftedSegmentWeights] at hNonzero
    split_ifs at hNonzero with hk
    · obtain ⟨⟨h0, h1⟩, -⟩ := RampProfileBounds.peakWindow_index_bounds hN hk
      exact ⟨le_trans hN.hKZeroNonpos h0, h1⟩
    · exact absurd rfl hNonzero

theorem sum_liftedProfile_eq (hN : ParameterSet h η β r k₀) (ω : WeightSystem) (j : ℕ) (k : ℤ) :
    ∑ l : Fin (segmentDegree β r + 1), (scaledSegmentWeights h η β r ω l j k : ℝ) = ∑ l : Fin (segmentDegree β r + 1), (levelFraction β r l : ℝ) * ω j k := by
  have hh := hN.h_pos
  have hr := hN.one_le_r
  have hFinLeBound : ∀ l : Fin (segmentDegree β r + 1), (l : ℕ) ≤ segmentDegree β r := fun l => by have := l.2; omega
  have e1 : ∀ l : Fin (segmentDegree β r + 1),
      (scaledSegmentWeights h η β r ω l j k : ℝ) = rampProfileValue h β r (ω j k) (r * ω j k) l (gridRightEndpoint h η k) := fun l => by
    rw [RampProfileBounds.liftedProfile_apply, Real.coe_toNNReal _ (RampProfileBounds.rampProfileValue_nonneg hh hr (hFinLeBound l) _ (NNReal.coe_nonneg _))]
  have e2 : ∀ l : Fin (segmentDegree β r + 1),
      ((levelFraction β r l : ℝ≥0) : ℝ) * ω j k = ((segmentDegree β r : ℝ) - (l : ℕ) + r) / shiftedLevelCount β r * ω j k := fun l => by
    have hc : ((segmentDegree β r - (l : ℕ) + r : ℕ) : ℝ) = (segmentDegree β r : ℝ) - (l : ℕ) + r := by
      rw [Nat.cast_add, Nat.cast_sub (hFinLeBound l)]
    rw [levelFraction, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, hc]
  rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_congr rfl fun l _ => e2 l]
  exact RampProfileBounds.sum_rampProfileValue hh hr _ _

theorem liftedProfile_sub_offset_eq (hN : ParameterSet h η β r k₀) {ω : WeightSystem} (hω : ∀ j k, ω j k ≤ 1) {i : ℕ}
    (heq : ∀ j k, DefectVanishesOn.overlapsBetaWindow η β k → ω j k = DefectVanishesOn.shiftedRampWeight r i j k) {l : ℕ} (hl : l ≤ segmentDegree β r) (j : ℕ) (k : ℤ) :
    Real.toNNReal ((scaledSegmentWeights h η β r ω l j k : ℝ) - segmentOffset β r) = shiftedSegmentWeights h η β r l (i + j) k ∧
      Real.toNNReal ((extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l j k : ℝ) - segmentOffset β r) = shiftedSegmentWeights h η β r l (i + j) k := by
  have hh := hN.h_pos
  have hr := hN.one_le_r
  have hθ := RampProfileBounds.segment_offset_nonneg hN
  by_cases hk : isPeakWindow h η β k
  · obtain ⟨⟨h0, h1⟩, hRangeProp⟩ := RampProfileBounds.peakWindow_index_bounds hN hk
    have hom : ((DefectVanishesOn.shiftedRampWeight r i j k : ℝ≥0) : ℝ) = max 0 (1 - ((i + j : ℕ) : ℝ) / r) := by
      simp only [DefectVanishesOn.shiftedRampWeight, Real.coe_toNNReal']
      push_cast
      exact max_comm _ _
    have hDefectEq : DefectVanishesOn.extendedProfile3 r η k₀ i j k = DefectVanishesOn.shiftedRampWeight r i j k := by
      simp only [DefectVanishesOn.extendedProfile3]
      exact ite_eq_left (show 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ from ⟨h0, h1⟩)
    constructor
    · rw [RampProfileBounds.liftedProfile_apply, Real.coe_toNNReal _ (RampProfileBounds.rampProfileValue_nonneg hh hr hl _ (NNReal.coe_nonneg _)),
        heq j k hRangeProp, hom]
      simp only [shiftedSegmentWeights, ite_eq_left hk]
    · simp only [extendedSegmentWeights, ite_eq_left hk, RampProfileBounds.rampGridProfile_apply]
      rw [Real.coe_toNNReal _ (RampProfileBounds.rampProfileValue_nonneg hh hr hl _ (NNReal.coe_nonneg _)), hDefectEq, hom]
      simp only [shiftedSegmentWeights, ite_eq_left hk]
  · have hPc : shiftedSegmentWeights h η β r l (i + j) k = 0 := by simp only [shiftedSegmentWeights, ite_eq_right hk]
    rw [hPc]
    constructor
    · rw [Real.toNNReal_eq_zero, sub_nonpos, RampProfileBounds.liftedProfile_apply,
        Real.coe_toNNReal _ (RampProfileBounds.rampProfileValue_nonneg          hh hr hl _ (NNReal.coe_nonneg _))]
      exact RampProfileBounds.rampProfileValue_le_offset_outside hN hk (NNReal.coe_nonneg  _) (by exact_mod_cast hω j k)
    · rw [Real.toNNReal_eq_zero, sub_nonpos]
      simp only [extendedSegmentWeights, ite_eq_right hk]
      split_ifs
      · rw [Real.coe_toNNReal']
        exact max_le (RampProfileBounds.shellConstant_le_offset                 hN) hθ
      · simpa using hθ
      · simpa using hθ

theorem unitSupport_lower_bound (hN : ParameterSet h η β r k₀) {l ν : ℕ} {k : ℤ} (hν : (ν : ℝ) ≤ β * r / 20)
    (hl : (l : ℝ) ≤ β * segmentDegree β r / 20) (hk : scaledHeight2 h * (1 - β / 20) ≤ h * Real.exp (k * η))
    (hk' : gridRightEndpoint h η k ≤ scaledHeight2 h * (1 + β / 20)) : β / 70 ≤ (shiftedSegmentWeights h η β r l ν k : ℝ) := by
  have hh := hN.h_pos; have hr := hN.one_le_r; have hβ := hN.betaPos; have hβ' := hN.beta_le_one_twentieth
  have hη := hN.etaPos
  have ha := RampProfileBounds.peakCenter_pos hh
  have hρ := RampProfileBounds.shiftedLevelCount_pos (β := β) hr
  have hD : 0 < 3 * scaledHeight2 h * (shiftedLevelCount β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) hρ
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hSegmentDegreeNonneg : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hLNonneg : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hStepProp : isPeakWindow h η β k :=
    ⟨le_trans (mul_le_mul_of_nonneg_left (by linarith) ha.le) hk,
      le_trans hk' (mul_le_mul_of_nonneg_left (by linarith) ha.le)⟩
  have hLowerBound : scaledHeight2 h * (1 - β / 20) ≤ gridRightEndpoint h η k :=
    le_trans hk (by unfold gridRightEndpoint; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le)
  have hNuDivLe : (ν : ℝ) / r ≤ β / 20 := by rw [div_le_iff₀ hr0]; linarith
  have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
    max_le zero_le_one (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ν) hr0.le])
  have hOneSubLeMax : 1 - β / 20 ≤ max 0 (1 - (ν : ℝ) / r) := le_max_of_le_right (by linarith)
  have hSegmentOffsetProductEq : segmentOffset β r * (3 * scaledHeight2 h * shiftedLevelCount β r) = (2 - β / 2) * segmentDegree β r * scaledHeight2 h := by
    unfold segmentOffset
    rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt (by linarith))]
    ring
  simp only [shiftedSegmentWeights, ite_eq_left hStepProp, Real.coe_toNNReal']
  refine le_trans ?_ (le_max_left _ _)
  rw [le_sub_iff_add_le]
  unfold rampProfileValue
  rw [le_div_iff₀ hD]
  generalize max 0 (1 - (ν : ℝ) / r) = b at hb1 hOneSubLeMax ⊢
  have hMulLeMulB : scaledHeight2 h * (1 - β / 20) ≤ scaledHeight2 h * b := mul_le_mul_of_nonneg_left hOneSubLeMax ha.le
  have hMulBLe : scaledHeight2 h * b ≤ scaledHeight2 h := mul_le_of_le_one_right ha.le hb1
  have hMulPosBeta := mul_pos ha hβ
  have hTLo : scaledHeight2 h * (1 - β / 4) ≤
      max 0 (6 * min (scaledHeight2 h * b) (gridRightEndpoint h η k) - 3 * scaledHeight2 h * b - 2 * gridRightEndpoint h η k) := by
    refine le_trans ?_ (le_max_right _ _)
    rcases le_total (scaledHeight2 h * b) (gridRightEndpoint h η k) with hm | hm
    · rw [min_eq_left hm]; linarith
    · rw [min_eq_right hm]; linarith
  generalize max 0 (6 * min (scaledHeight2 h * b) (gridRightEndpoint h η k) - 3 * scaledHeight2 h * b - 2 * gridRightEndpoint h η k) = T at hTLo ⊢
  have hs : 0 ≤ (segmentDegree β r : ℝ) / 2 - l := by nlinarith [mul_le_mul_of_nonneg_right hβ' hSegmentDegreeNonneg]
  have e1 : scaledHeight2 h * (1 - β / 4) * ((segmentDegree β r : ℝ) / 2 - l) ≤ T * ((segmentDegree β r : ℝ) / 2 - l) :=
    mul_le_mul_of_nonneg_right hTLo hs
  have e2 : 0 ≤ scaledHeight2 h * segmentDegree β r * (b - (1 - β / 20)) := mul_nonneg (mul_nonneg ha.le hSegmentDegreeNonneg) (by linarith)
  have hSlackNonneg : 0 ≤ scaledHeight2 h * r * (b - (1 - β / 20)) := mul_nonneg (mul_nonneg ha.le hr0.le) (by linarith)
  have hMulLLe : scaledHeight2 h * l ≤ scaledHeight2 h * (β * segmentDegree β r / 20) := mul_le_mul_of_nonneg_left hl ha.le
  have hBetaLNonneg : 0 ≤ scaledHeight2 h * β * l := mul_nonneg (mul_nonneg ha.le hβ.le) hLNonneg
  have hMulBetaLe : scaledHeight2 h * r * β ≤ scaledHeight2 h * r * (1 / 20) := mul_le_mul_of_nonneg_left hβ' (mul_nonneg ha.le hr0.le)
  have hScaledHeightBetaDegreeNonneg : 0 ≤ scaledHeight2 h * β * segmentDegree β r := mul_nonneg (mul_nonneg ha.le hβ.le) hSegmentDegreeNonneg
  have hMulRNonneg : 0 ≤ scaledHeight2 h * r := mul_nonneg ha.le hr0.le
  have hShiftedLevelCountCastEq : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
  rw [hShiftedLevelCountCastEq] at hSegmentOffsetProductEq ⊢
  linarith

theorem levelFraction_mul_le_averaged (hN : ParameterSet h η β r k₀) (i : ℕ) (l : Fin (segmentDegree β r + 1)) (j : ℕ) (k : ℤ) :
    levelFraction β r l * DefectVanishesOn.extendedProfile3 r η k₀ i j k ≤ averagedWeightProfile h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l j k := by
  have hω := RampProfileBounds.withinBounds_roundingExcess hN i
  rw [levelFraction, div_mul_eq_mul_div]
  simp only [averagedWeightProfile, modifiedWeights, extendedScaledWeights]
  refine div_le_div_of_nonneg_right ?_ zero_le
  by_cases h1 : isPeakWindow h η β k
  · simp only [ite_eq_left h1, Nat.cast_add, add_mul, le_refl]
  · by_cases h2 : InLowerRange η k₀ k
    · simp only [ite_eq_right h1, ite_eq_left h2]
      by_cases hj : j < r
      · simp only [ite_eq_left hj, mul_one]
        calc ((segmentDegree β r - (l : ℕ) + r : ℕ) : ℝ≥0) * DefectVanishesOn.extendedProfile3 r η k₀ i j k ≤ ((segmentDegree β r - (l : ℕ) + r : ℕ) : ℝ≥0) :=
              mul_le_of_le_one_right zero_le (hω.2.1 j k)
          _ ≤ _ := by
              rw [← Nat.cast_add]
              exact_mod_cast (by omega : segmentDegree β r - (l : ℕ) + r ≤ segmentDegree β r - (l : ℕ) + (2 * r - j))
      · simp only [ite_eq_right hj, hω.2.2.1 j k (by omega), mul_zero, add_zero, le_refl]
    · have hz : DefectVanishesOn.extendedProfile3 r η k₀ i j k = 0 := by
        by_contra h0
        exact h2 (hω.2.2.2 j k h0)
      simp only [ite_eq_right h1, ite_eq_right h2, hz, mul_zero, add_zero, le_refl]

end ZetaTheory.SieveParams
