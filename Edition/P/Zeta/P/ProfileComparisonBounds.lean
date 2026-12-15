/- Reading edition
Characterizes window membership through prefix bounds and shows rounding excess at most
one, profile values at most 2/3, and interpolated profiles dominated by three times the
indicator step.
-/

module

public import P.Zeta.I.InterpolatedLayerProfiles
public import P.Zeta.W.WeightProfileSupportBounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.SieveParams.averagedWeightProfile.ProfileComparison

open ZeroEstimates AuxiliaryTheory ZetaTheory.SieveParams

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem mem_window_iff_prefix (hh : 0 < h) (hη : 0 < η) {μ : ℝ} {k : ℤ}
    (h1 : h * Real.exp (k * η) < μ) (h2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ shellInterval h η k₀ ↔ InLowerRange η k₀ k := by
  have hExpMono : ∀ {x y : ℝ}, x ≤ y → h * Real.exp (x * η) ≤ h * Real.exp (y * η) := fun hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hη.le)) hh.le
  unfold shellInterval InLowerRange
  change (_ < μ ∧ μ ≤ _) ↔ _
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast (by omega : k + 1 ≤ k₀)
      linarith [hExpMono hk']
    · by_contra hk
      have hk' : (logTwoIndex η : ℝ) ≤ k := by exact_mod_cast (by omega : logTwoIndex η ≤ k)
      linarith [hExpMono hk']
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · have : (k₀ : ℝ) ≤ k := by exact_mod_cast hA
      linarith [hExpMono this]
    · have : (k : ℝ) + 1 ≤ logTwoIndex η := by exact_mod_cast (by omega : k + 1 ≤ logTwoIndex η)
      linarith [hExpMono this]

theorem roundingExcess_le_one2 (i j : ℕ) (k : ℤ) : DefectVanishesOn.extendedProfile3 r η k₀ i j k ≤ 1 := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact zero_le_one
      | exact Real.toNNReal_le_one.mpr (by linarith)

theorem profile_le_two_thirds (hN : ParameterSet h η β r k₀) {b : ℝ} (hNonneg6 : 0 ≤ b) (hb1 : b ≤ 1) (l : ℕ) (μ : ℝ) :
    rampProfileValue h β r b (r * b) l μ ≤ 2 / 3 := by
  have ha : 0 < scaledHeight2 h := by unfold scaledHeight2; linarith [hN.h_pos]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hWeightNonneg11 : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hρ : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
  have hden : 0 < 3 * scaledHeight2 h * (shiftedLevelCount β r : ℝ) := by rw [hρ]; nlinarith
  have hab : 0 ≤ scaledHeight2 h * b := mul_nonneg ha.le hNonneg6
  have hlNonneg : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold rampProfileValue
  set M := max 0 (6 * min (scaledHeight2 h * b) μ - 3 * scaledHeight2 h * b - 2 * μ) with hM
  have hMNonneg : 0 ≤ M := le_max_left _ _
  have hMLeScaledB : M ≤ scaledHeight2 h * b :=
    max_le hab (by linarith [min_le_left (scaledHeight2 h * b) μ, min_le_right (scaledHeight2 h * b) μ])
  have h1 : M * ((segmentDegree β r : ℝ) / 2 - l) ≤ scaledHeight2 h * b * ((segmentDegree β r : ℝ) / 2) :=
    calc M * ((segmentDegree β r : ℝ) / 2 - l) ≤ M * ((segmentDegree β r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hMNonneg
      _ ≤ scaledHeight2 h * b * ((segmentDegree β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hMLeScaledB (by positivity)
  have h2 : scaledHeight2 h * b * (3 * r + 2 * segmentDegree β r) ≤ scaledHeight2 h * (3 * r + 2 * segmentDegree β r) := by
    have hb' : scaledHeight2 h * b ≤ scaledHeight2 h := by nlinarith
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  have h3 : 0 ≤ scaledHeight2 h * r := by positivity
  rw [div_le_iff₀ hden, hρ]
  nlinarith [h1, h2, h3]

theorem extended_segment_weight_le_one_sub (hN : ParameterSet h η β r k₀) (i l j : ℕ) (k : ℤ) :
    ((extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l j k : ℝ≥0) : ℝ) ≤ 1 - 10 * η := by
  have hTenEtaLe : 10 * η ≤ 1 / 200 := by linarith [hN.etaLe, hN.beta_le_one_twentieth]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hWeightNonneg11 : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hρ : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
  have hb1 : (DefectVanishesOn.extendedProfile3 r η k₀ i j k : ℝ) ≤ 1 := by exact_mod_cast roundingExcess_le_one2 i j k
  unfold extendedSegmentWeights
  split_ifs with hI hW hj
  · unfold rampGridProfile
    rw [Real.coe_toNNReal']
    refine max_le ?_ (by linarith)
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    linarith [profile_le_two_thirds hN (NNReal.coe_nonneg (DefectVanishesOn.extendedProfile3 r η k₀ i j k)) hb1 l (gridRightEndpoint h η k)]
  · rw [Real.coe_toNNReal']
    refine max_le ?_ (by linarith)
    have hden : 0 < 3 * (shiftedLevelCount β r : ℝ) := by rw [hρ]; linarith
    rw [div_le_iff₀ hden, hρ]
    nlinarith [mul_nonneg hN.betaPos.le hWeightNonneg11]
  all_goals simp only [NNReal.coe_zero]; linarith

theorem interp_le_three_indicator {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : ParameterSet h η β r k₀) (i : ℕ) (l : Fin (segmentDegree β r + 1)) (j : ℕ)
    (μ : ℝ) : shellAdjustedTable h η β r k₀ i l j μ ≤ ((3 : ℕ) : ℝ≥0) * segmentScale h β r * indicatorStep h η r k₀ j μ := by
  classical
  have hh := hN.h_pos
  have hη := hN.etaPos
  have ha : 0 < scaledHeight2 h := by unfold scaledHeight2; linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hρ : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
  have hRhoPos : (0 : ℝ) < shiftedLevelCount β r := by rw [hρ]; positivity
  have hARhoPos : 0 < scaledHeight2 h * shiftedLevelCount β r := mul_pos ha hRhoPos
  have hThreeARhoPos : 0 < 3 * scaledHeight2 h * (shiftedLevelCount β r : ℝ) := by nlinarith
  have hScaledRhoEtaPos : 0 < 30 * scaledHeight2 h * (shiftedLevelCount β r : ℝ) * η := by nlinarith
  have hl : (l : ℕ) ≤ segmentDegree β r := Nat.lt_succ_iff.mp l.isLt
  have hIndexAux := withinBounds_weightAt_excess hN i hl
  unfold shellAdjustedTable indicatorStep WeightSystem.toBoundedStep
  by_cases hμ : 0 < μ
  · simp only [hμ, if_true]
    set k : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hk
    have hx : Real.log (μ / h) / η * η = Real.log (μ / h) := div_mul_cancel₀ _ hη.ne'
    have hkLtLogRatio : (k : ℝ) < Real.log (μ / h) / η := by
      rw [hk]; push_cast; linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
    have hLogRatioLeKAddOne : Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
      rw [hk]; push_cast; linarith [Int.le_ceil (Real.log (μ / h) / η)]
    have hMuDivHPos : 0 < μ / h := div_pos hμ hh
    have h1 : h * Real.exp (k * η) < μ := by
      have hlt : (k : ℝ) * η < Real.log (μ / h) := by rw [← hx]; exact mul_lt_mul_of_pos_right hkLtLogRatio hη
      have he := Real.exp_lt_exp.mpr hlt
      rw [Real.exp_log hMuDivHPos, lt_div_iff₀ hh] at he
      linarith
    have h2 : μ ≤ h * Real.exp ((k + 1) * η) := by
      have hle : Real.log (μ / h) ≤ ((k : ℝ) + 1) * η := by
        rw [← hx]; exact mul_le_mul_of_nonneg_right hLogRatioLeKAddOne hη.le
      have he := Real.exp_le_exp.mpr hle
      rw [Real.exp_log hMuDivHPos, div_le_iff₀ hh] at he
      linarith
    have hMuMemIff : μ ∈ shellInterval h η k₀ ↔ InLowerRange η k₀ k := mem_window_iff_prefix hh hη h1 h2
    by_cases hjCond : j < r ∧ InLowerRange η k₀ k
    · rw [if_pos hjCond, if_pos hjCond.1, Set.indicator_apply, if_pos (hMuMemIff.2 hjCond.2)]
      have hP := extended_segment_weight_le_one_sub hN i l j k
      rw [← NNReal.coe_le_coe]
      have hm := mul_le_mul_of_nonneg_left hP hThreeARhoPos.le
      have hTripleCast : (((3 : ℕ) : ℝ≥0) * segmentScale h β r : ℝ) = 3 * scaledHeight2 h * shiftedLevelCount β r := by
        unfold segmentScale
        rw [Real.coe_toNNReal _ hARhoPos.le]
        push_cast
        ring
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, mul_one]
      rw [hTripleCast, Real.coe_toNNReal _ hThreeARhoPos.le, Real.coe_toNNReal _ hScaledRhoEtaPos.le]
      nlinarith [hm]
    · have hP0 : extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l j k = 0 := by
        by_contra hNonzero
        obtain ⟨hk₁, hk₂⟩ := hIndexAux.2.2.2 j k hNonzero
        by_cases hj : j < r
        · exact hjCond ⟨hj, hk₁, hk₂⟩
        · exact hNonzero (hIndexAux.2.2.1 j k (not_lt.mp hj))
      have hI0 : (if j < r then (shellInterval h η k₀).indicator
          (fun _ => Real.toNNReal (30 * scaledHeight2 h * shiftedLevelCount β r * η)) μ else 0) = 0 := by
        split_ifs with hj
        · rw [Set.indicator_apply, if_neg (fun hm => hjCond ⟨hj, hMuMemIff.1 hm⟩)]
        · rfl
      rw [if_neg hjCond, hP0, hI0]
      simp
  · have hI0 : (if j < r then (shellInterval h η k₀).indicator
        (fun _ => Real.toNNReal (30 * scaledHeight2 h * shiftedLevelCount β r * η)) μ else 0) = 0 := by
      split_ifs with hj
      · refine Set.indicator_apply_eq_zero.mpr fun hm => ?_
        have hA : h * Real.exp (k₀ * η) < μ := hm.1
        have := mul_pos hh (Real.exp_pos (k₀ * η))
        exact absurd (this.trans hA) hμ
      · rfl
    simp only [hμ, if_false, hI0]
    simp

end ZetaTheory.SieveParams.averagedWeightProfile.ProfileComparison
