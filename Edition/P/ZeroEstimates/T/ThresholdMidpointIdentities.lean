/- Reading edition
Establishes monotonicity and bounds for recursive thresholds and midpoints, identifies
adjacent adjusted profiles with their common midpoint, and computes its positive excess.
-/

module
public import P.ZeroEstimates.T.ThresholdDecayAndAverageIdentities

@[expose] public section

noncomputable section
namespace ZeroEstimates.ExceptionRate

open scoped BigOperators

variable {e al lamShift : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

namespace MidpointEstimates

theorem threshold_cap_eq_half_one_sub_max : thresholdCap al lamShift = (1 - max (indicatorWeight al lamShift) 0) / 2 := by
  unfold thresholdCap indicatorWeight
  rcases le_total (2 * al - 1 - 2 * lamShift) 0 with hg | hg
  · have h1 : (1 : ℝ) / 2 ≤ 1 - al + lamShift := by linarith
    rw [max_eq_right hg, min_eq_left h1]
    norm_num
  · have h1 : 1 - al + lamShift ≤ (1 : ℝ) / 2 := by linarith
    rw [max_eq_left hg, min_eq_right h1]
    ring

theorem threshold_nonneg4 (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) : 0 ≤ T e al lamShift ω i := by
  cases i with
  | zero =>
    have h1 := h.al_le_one
    have h2 := h.pos_twisted
    have h3 := h.nonneg5 0
    have h4 := h.power_bound
    simp only [T, thresholdCap, exceptionRateNNReal]
    exact le_min (le_min (by norm_num) (by linarith)) (by linarith)
  | succ i =>
    simp only [T]
    exact le_max_left _ _

theorem threshold_le_half (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) : T e al lamShift ω i ≤ (1 - max (indicatorWeight al lamShift) 0) / 2 := by
  rw [← threshold_cap_eq_half_one_sub_max]
  induction i with
  | zero =>
    simp only [T]
    exact min_le_left _ _
  | succ i ih =>
    simp only [T]
    exact max_le ((threshold_nonneg4 h i).trans ih) ((min_le_left _ _).trans ((min_le_left _ _).trans ih))

theorem threshold_succ (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) :
    T e al lamShift ω (i + 1) = max 0 (min (T e al lamShift ω i) (T e al lamShift ω i + ω i + ω (i + 1) - 2 * e)) := by
  have hT := threshold_le_half h i
  have hs := h.hOmegaStep i
  have key : min (T e al lamShift ω i) (T e al lamShift ω i + ω i + ω (i + 1) - 2 * e) ≤ ω (i + 1) + 1 - exceptionRateNNReal e := by
    by_contra hc
    push_neg at hc
    have h1 := hc.trans_le (min_le_left _ _)
    have h2 := hc.trans_le (min_le_right _ _)
    unfold exceptionRateNNReal at h1 h2
    linarith
  simp only [T]
  rw [min_right_comm, min_eq_left key]

theorem T_succ_le (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) : T e al lamShift ω (i + 1) ≤ T e al lamShift ω i := by
  rw [threshold_succ h]
  exact max_le (threshold_nonneg4 h i) (min_le_left _ _)

theorem kappa_nonneg_and_le_T (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) :
    0 ≤ cappedThreshold e al lamShift ω i ∧ cappedThreshold e al lamShift ω i ≤ T e al lamShift ω i := by
  have h0 := threshold_nonneg4 h i
  unfold cappedThreshold
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_min h0 h.pos_twisted.le, min_le_left _ _⟩

theorem kappa_eq_zero_of_T_eq_zero (h : satisfiesStageHypotheses e al lamShift ω n i₀) {i : ℕ} (hi : T e al lamShift ω i = 0) : cappedThreshold e al lamShift ω i = 0 := by
  have := kappa_nonneg_and_le_T h i
  rw [hi] at this
  exact le_antisymm this.2 this.1

theorem q_succ_le (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) :
    q e al lamShift ω n i = cappedThreshold e al lamShift ω i + T e al lamShift ω (i + 1) + q e al lamShift ω n (i + 1) := by
  unfold q
  by_cases hBounds2 : i + 1 < n
  · have hmem : i + 1 ∈ Finset.Ioo i n := Finset.mem_Ioo.mpr ⟨Nat.lt_succ_self i, hBounds2⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have he : (Finset.Ioo i n).erase (i + 1) = Finset.Ioo (i + 1) n := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_Ioo]
      omega
    rw [he]
    ring
  · have hT : T e al lamShift ω (i + 1) = 0 := (T_antitone_and_eventually_zero h).2 _ (by omega)
    have h1 : ∑ l ∈ Finset.Ioo i n, (T e al lamShift ω l + cappedThreshold e al lamShift ω l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    have h2 : ∑ l ∈ Finset.Ioo (i + 1) n, (T e al lamShift ω l + cappedThreshold e al lamShift ω l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    rw [h1, h2, hT, kappa_eq_zero_of_T_eq_zero h hT]
    ring

theorem partial_sum_nonneg (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) : 0 ≤ q e al lamShift ω n i := by
  unfold q
  exact add_nonneg (kappa_nonneg_and_le_T h i).1
    (Finset.sum_nonneg fun l _ => add_nonneg (threshold_nonneg4 h l) (kappa_nonneg_and_le_T h l).1)

theorem q_eq_zero_of_T_eq_zero (h : satisfiesStageHypotheses e al lamShift ω n i₀) {j : ℕ} (hj : T e al lamShift ω j = 0) : q e al lamShift ω n j = 0 := by
  have hz : ∀ l, j ≤ l → T e al lamShift ω l = 0 := fun l hl =>
    le_antisymm ((antitone_nat_of_succ_le (T_succ_le h) hl).trans hj.le) (threshold_nonneg4 h l)
  unfold q
  rw [kappa_eq_zero_of_T_eq_zero h hj, Finset.sum_eq_zero fun l hl => by
    rw [Finset.mem_Ioo] at hl
    rw [hz l hl.1.le, kappa_eq_zero_of_T_eq_zero h (hz l hl.1.le), add_zero], add_zero]

theorem firstMoment_eq (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) :
    mean2 e al lamShift ω n i = q e al lamShift ω n (i + 1) + T e al lamShift ω (i + 1) +
      (ω i + ω (i + 1) + 1 + T e al lamShift ω i - T e al lamShift ω (i + 1)) / 2 := by
  unfold mean2 a' c' p tau2
  rw [q_succ_le h i]
  ring

theorem raw_lower_le_raw_upper_succ (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) : c' e al lamShift ω n i ≤ a' e al lamShift ω n (i + 1) := by
  have hT := threshold_le_half h i
  have hT' := threshold_le_half h (i + 1)
  have hs := h.hOmegaStep i
  unfold a' c' p tau2
  rw [q_succ_le h i]
  linarith

theorem lower_profile_eq_midpoint (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) : lowerProfile e al lamShift ω n i = mean2 e al lamShift ω n i := by
  have := raw_lower_le_raw_upper_succ h i
  have hle : c' e al lamShift ω n i ≤ mean2 e al lamShift ω n i := by
    unfold mean2
    linarith
  unfold lowerProfile
  exact max_eq_right hle

theorem upperProfile_succ_le (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) : upperProfile2 e al lamShift ω n (i + 1) = mean2 e al lamShift ω n i := by
  have := raw_lower_le_raw_upper_succ h i
  have hle : mean2 e al lamShift ω n i ≤ a' e al lamShift ω n (i + 1) := by
    unfold mean2
    linarith
  simp only [upperProfile2]
  exact min_eq_right hle

theorem midpoint_pos_part_eq_lower_excess (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) :
    max (mean2 e al lamShift ω n i - exceptionRateNNReal e) 0 = lowerExcess e al lamShift ω n i := by
  have hsucc := threshold_succ h i
  have h0 := threshold_nonneg4 h i
  have hStep := partial_sum_nonneg h (i + 1)
  rw [firstMoment_eq h i]
  unfold lowerExcess sideLength3 ThresholdIteration.lowerThreshold2 exceptionRateNNReal
  rw [q_succ_le h i]
  rcases le_or_gt 0 (ω i + ω (i + 1) - 2 * e) with hs | hs
  · have hT : T e al lamShift ω (i + 1) = T e al lamShift ω i := by
      rw [hsucc, min_eq_left (by linarith : T e al lamShift ω i ≤ T e al lamShift ω i + ω i + ω (i + 1) - 2 * e),
        max_eq_right h0]
    rw [hT]
    refine (max_eq_left ?_).trans ?_
    · linarith
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (ω i + ω (i + 1)) / 2 - e)]
      ring
  · have hb : max ((ω i + ω (i + 1)) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    rw [hb]
    rcases le_or_gt 0 (T e al lamShift ω i + ω i + ω (i + 1) - 2 * e) with ht | ht
    · have hT : T e al lamShift ω (i + 1) = T e al lamShift ω i + ω i + ω (i + 1) - 2 * e := by
        rw [hsucc, min_eq_right (by linarith : T e al lamShift ω i + ω i + ω (i + 1) - 2 * e ≤ T e al lamShift ω i),
          max_eq_right ht]
      rw [hT]
      refine (max_eq_left ?_).trans ?_
      · linarith
      · ring
    · have hT : T e al lamShift ω (i + 1) = 0 := by
        rw [hsucc, min_eq_right (by linarith : T e al lamShift ω i + ω i + ω (i + 1) - 2 * e ≤ T e al lamShift ω i),
          max_eq_left ht.le]
      rw [hT, q_eq_zero_of_T_eq_zero h hT]
      refine (max_eq_right ?_).trans ?_
      · linarith
      · ring

theorem upperExcess_succ_le_max (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) : upperExcess e al lamShift ω n (i + 1) = lowerExcess e al lamShift ω n i := by
  unfold upperExcess lowerExcess p tau2 scaledThreshold sideLength3 ThresholdIteration.upperThreshold2 ThresholdIteration.lowerThreshold2 ThresholdIteration.shiftedProfile2
  rw [if_neg (Nat.add_one_ne_zero i), Nat.add_sub_cancel, q_succ_le h i]
  ring

theorem half_le_midpoint (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) : 1 / 2 ≤ mean2 e al lamShift ω n i := by
  rw [firstMoment_eq h i]
  have := partial_sum_nonneg h (i + 1)
  have := threshold_nonneg4 h (i + 1)
  have := T_succ_le h i
  have := h.nonneg5 i
  have := h.nonneg5 (i + 1)
  linarith

theorem midpoint_succ_le (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) : mean2 e al lamShift ω n (i + 1) ≤ mean2 e al lamShift ω n i := by
  rw [firstMoment_eq h i, firstMoment_eq h (i + 1), q_succ_le h (i + 1)]
  have := (kappa_nonneg_and_le_T h (i + 1)).1
  have := threshold_nonneg4 h i
  have := threshold_nonneg4 h (i + 1 + 1)
  have := h.antitone3 (show i ≤ i + 1 + 1 by omega)
  linarith

theorem midpoint_zero_le_raw_upper_zero (h : satisfiesStageHypotheses e al lamShift ω n i₀) : mean2 e al lamShift ω n 0 ≤ a' e al lamShift ω n 0 := by
  have := (kappa_nonneg_and_le_T h 0).1
  have := threshold_nonneg4 h (0 + 1)
  have := threshold_le_half h 0
  have := le_max_right (indicatorWeight al lamShift) 0
  have := h.antitone3 (Nat.zero_le (0 + 1))
  unfold mean2 a' c' p tau2
  rw [q_succ_le h 0]
  linarith

end MidpointEstimates

end ZeroEstimates.ExceptionRate
