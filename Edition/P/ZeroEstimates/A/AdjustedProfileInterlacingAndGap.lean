/- Reading edition
Proves that adjusted profiles interlace above one half, computes their positive excesses,
and characterizes the truncated gap and the case of positive residual.
-/

module
public import P.ZeroEstimates.T.ThresholdDecayAndAverageIdentities
import P.ZeroEstimates.T.ThresholdGapDecomposition

@[expose] public section

noncomputable section
namespace ZeroEstimates.ExceptionRate

open scoped BigOperators

variable {e al lamShift : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

theorem profile_half_bounds_and_interlacing (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) (hi : i < n) :
    1 / 2 ≤ upperProfile2 e al lamShift ω n i ∧ 1 / 2 ≤ lowerProfile e al lamShift ω n i ∧ lowerProfile e al lamShift ω n i ≤ upperProfile2 e al lamShift ω n i ∧
      upperProfile2 e al lamShift ω n (i + 1) ≤ lowerProfile e al lamShift ω n i := by
  have hY : lowerProfile e al lamShift ω n i = mean2 e al lamShift ω n i := MidpointEstimates.lower_profile_eq_midpoint h i
  have hXY : lowerProfile e al lamShift ω n i ≤ upperProfile2 e al lamShift ω n i := by
    rw [hY]
    cases i with
    | zero =>
      simp only [upperProfile2]
      exact MidpointEstimates.midpoint_zero_le_raw_upper_zero h
    | succ j =>
      rw [MidpointEstimates.upperProfile_succ_le h j]
      exact MidpointEstimates.midpoint_succ_le h j
  have hm := MidpointEstimates.half_le_midpoint h i
  refine ⟨by linarith, by rw [hY]; exact hm, hXY, (MidpointEstimates.upperProfile_succ_le h i).le.trans hY.ge⟩

theorem upper_profile_at_n_eq_half (h : satisfiesStageHypotheses e al lamShift ω n i₀) : upperProfile2 e al lamShift ω n n = 1 / 2 := by
  have hn := h.hNBound5
  have he := h.tPowInvPos
  have hn3 : i₀ + 3 ≤ n := by
    have : (0 : ℝ) < 1 / (2 * e) := by positivity
    exact_mod_cast (show ((i₀ + 3 : ℕ) : ℝ) ≤ n by push_cast; linarith)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hTm : T e al lamShift ω m = 0 := (T_antitone_and_eventually_zero h).2 m (by omega)
  have hSuccZero : T e al lamShift ω (m + 1) = 0 := (T_antitone_and_eventually_zero h).2 (m + 1) (by omega)
  rw [MidpointEstimates.upperProfile_succ_le h m, MidpointEstimates.firstMoment_eq h m, hTm, hSuccZero, MidpointEstimates.q_eq_zero_of_T_eq_zero h hSuccZero, h.zero_of_ge m (by omega),
    h.zero_of_ge (m + 1) (by omega)]
  norm_num

theorem profile_pos_parts_eq_excesses (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) (hi : i < n) :
    max (upperProfile2 e al lamShift ω n i - exceptionRateNNReal e) 0 = upperExcess e al lamShift ω n i ∧ max (lowerProfile e al lamShift ω n i - exceptionRateNNReal e) 0 = lowerExcess e al lamShift ω n i := by
  refine ⟨?_, by rw [MidpointEstimates.lower_profile_eq_midpoint h i]; exact MidpointEstimates.midpoint_pos_part_eq_lower_excess h i⟩
  cases i with
  | zero =>
    simp only [upperProfile2]
    exact MidpointEstimates.raw_upper_zero_pos_part_eq_excess h
  | succ j => rw [MidpointEstimates.upperProfile_succ_le h j, MidpointEstimates.midpoint_pos_part_eq_lower_excess h j, MidpointEstimates.upperExcess_succ_le_max h j]

theorem gap_mem_Icc (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) (hi : i < n) : 0 ≤ d e al lamShift ω n i ∧ d e al lamShift ω n i ≤ 1 := by
  rw [MidpointEstimates.gap_eq_sum]
  have hk := MidpointEstimates.kappa_nonneg_and_le_T h i
  have hT := MidpointEstimates.threshold_le_half h i
  have hb := (average_interlacing h i).1
  have hs := (average_gap_bounds h i).1
  unfold tau2
  constructor <;> linarith

theorem hHomSmul (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) (hi : i < n) {r : ℝ} (hr : 0 ≤ r) (hra : min 1 r = al) :
    max (2 * min (d e al lamShift ω n i) r - d e al lamShift ω n i - 2 * lamShift) 0 =
      tau2 e al lamShift ω i + scaledThreshold e al lamShift ω i - sideLength3 e ω i := by
  have hd := gap_mem_Icc h i hi
  have hMinEq : min (d e al lamShift ω n i) r = min (d e al lamShift ω n i) al := by
    rcases le_total r 1 with h1 | h1
    · congr 1
      rw [← hra, min_eq_right h1]
    · have hAlEqOne : al = 1 := by rw [← hra, min_eq_left h1]
      rw [min_eq_left (hd.2.trans  h1)]
      exact (min_eq_left (hd.2.trans hAlEqOne.ge)).symm
  rw [hMinEq, (MidpointEstimates.positive_part_eq h i hd.2).1]
  ring

theorem kappa_eq_and_d_le_of_tau_pos (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) (hi : i < n) (ht : 0 < tau2 e al lamShift ω i) :
    cappedThreshold e al lamShift ω i = lamShift ∧ d e al lamShift ω n i ≤ al :=
  (MidpointEstimates.positive_part_eq h i (gap_mem_Icc h i hi).2).2 ht

end ZeroEstimates.ExceptionRate
