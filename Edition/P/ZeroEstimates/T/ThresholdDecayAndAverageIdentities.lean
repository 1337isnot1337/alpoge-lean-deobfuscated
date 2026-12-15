/- Reading edition
Proves eventual vanishing of recursive thresholds, bounds and interlacing for cumulative
sums and truncated averages, and a weighted sum identity involving squared averages.
-/

module
public import P.ZeroEstimates.T.ThresholdProfileConstruction

@[expose] public section

noncomputable section
namespace ZeroEstimates.ExceptionRate

open scoped BigOperators

variable {e al lamShift : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

theorem pos_part_sq_eq_mul (u : ℝ) : max u 0 ^ 2 = max u 0 * u := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu]; ring
  · rw [max_eq_left hu]; ring

theorem pos_part_sub_le_pos_part_sub (a b : ℝ) : max a 0 - max b 0 ≤ max (a - b) 0 := by
  have h1 : a ≤ max (a - b) 0 + max b 0 := by linarith [le_max_left (a - b) 0, le_max_left b 0]
  have h2 : (0 : ℝ) ≤ max (a - b) 0 + max b 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  linarith [max_le h1 h2]

theorem index_add_three_le (h : satisfiesStageHypotheses e al lamShift ω n i₀) : i₀ + 3 ≤ n := by
  have he := h.tPowInvPos
  have hp : (0 : ℝ) < 1 / (2 * e) := by positivity
  have : (i₀ : ℝ) + 3 ≤ n := by linarith [h.hNBound5]
  exact_mod_cast this

theorem threshold_eq_zero_of_le : T e al lamShift ω 0 = min (thresholdCap al lamShift) (ω 0 + 1 - exceptionRateNNReal e) := rfl

theorem threshold_succ (i : ℕ) : T e al lamShift ω (i + 1) =
    max 0 (min (min (T e al lamShift ω i) (ω (i + 1) + 1 - exceptionRateNNReal e)) (T e al lamShift ω i + ω i + ω (i + 1) - 2 * e)) := rfl

theorem threshold_cap_le_half : thresholdCap al lamShift ≤ 1 / 2 := min_le_left _ _

theorem threshold_nonneg4 (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) : 0 ≤ T e al lamShift ω i := by
  cases i with
  | zero =>
    rw [threshold_eq_zero_of_le]
    refine le_min ?_ ?_
    · unfold thresholdCap; exact le_min (by norm_num) (by linarith [h.al_le_one, h.pos_twisted])
    · unfold exceptionRateNNReal; linarith [h.nonneg5 0, h.power_bound]
  | succ i => rw [threshold_succ]; exact le_max_left _ _

theorem T_succ_le (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) : T e al lamShift ω (i + 1) ≤ T e al lamShift ω i := by
  rw [threshold_succ]; exact max_le (threshold_nonneg4 h i) ((min_le_left _ _).trans (min_le_left _ _))

theorem T_le_threshold_cap (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) : T e al lamShift ω i ≤ thresholdCap al lamShift := by
  induction i with
  | zero => rw [threshold_eq_zero_of_le]; exact min_le_left _ _
  | succ i ih => exact (T_succ_le h i).trans ih

theorem T_tail_le_linear_decay (h : satisfiesStageHypotheses e al lamShift ω n i₀) (k : ℕ) :
    T e al lamShift ω (i₀ + k) ≤ max 0 (1 / 2 - 2 * e * k) := by
  induction k with
  | zero =>
    simp only [add_zero, Nat.cast_zero, mul_zero, sub_zero]
    exact (T_le_threshold_cap h _).trans (threshold_cap_le_half.trans (le_max_right _ _))
  | succ k ih =>
    have hOmegaSuccZero : ω (i₀ + k + 1) = 0 := h.zero_of_ge _ (by omega)
    have hOmegaZero : ω (i₀ + k) = 0 := h.zero_of_ge _ (by omega)
    have h1 : T e al lamShift ω (i₀ + k + 1) ≤ max 0 (T e al lamShift ω (i₀ + k) - 2 * e) := by
      rw [threshold_succ, hOmegaSuccZero, hOmegaZero]
      exact max_le_max le_rfl ((min_le_right _ _).trans (by linarith))
    show T e al lamShift ω (i₀ + k + 1) ≤ _
    push_cast
    refine h1.trans (max_le (le_max_left _ _) ?_)
    rcases le_total (1 / 2 - 2 * e * k) 0 with hk | hk
    · rw [max_eq_left hk] at ih
      linarith [h.tPowInvPos, le_max_left (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]
    · rw [max_eq_right hk] at ih
      linarith [le_max_right (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]

theorem T_eq_zero_of_pred_n_le (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) (hi : n - 1 ≤ i) : T e al lamShift ω i = 0 := by
  have he := h.tPowInvPos
  have hn3 := index_add_three_le h
  obtain ⟨k, rfl⟩ : ∃ k, i = i₀ + k := ⟨i - i₀, by omega⟩
  have hk : (n : ℝ) ≤ i₀ + k + 1 := by exact_mod_cast (show n ≤ i₀ + k + 1 by omega)
  have hk' : 1 / (2 * e) + 2 ≤ (k : ℝ) := by linarith [h.hNBound5]
  have h2 : 2 * e * (1 / (2 * e) + 2) ≤ 2 * e * k := mul_le_mul_of_nonneg_left hk' (by linarith)
  have h1 : 2 * e * (1 / (2 * e) + 2) = 1 + 4 * e := by
    rw [mul_add, mul_one_div_cancel (by linarith : (2 : ℝ) * e ≠ 0)]; ring
  have hT := T_tail_le_linear_decay h k
  rw [max_eq_left (by linarith)] at hT
  exact le_antisymm hT (threshold_nonneg4 h _)

theorem threshold_nonneg (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) : 0 ≤ cappedThreshold e al lamShift ω i := by
  unfold cappedThreshold
  split_ifs
  · exact threshold_nonneg4 h i
  · exact le_min (threshold_nonneg4 h i) h.pos_twisted.le

theorem kappa_le_T (i : ℕ) : cappedThreshold e al lamShift ω i ≤ T e al lamShift ω i := by
  unfold cappedThreshold
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem q_eq_kappa_add_T_succ_add_q_succ (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) :
    q e al lamShift ω n i = cappedThreshold e al lamShift ω i + T e al lamShift ω (i + 1) + q e al lamShift ω n (i + 1) := by
  unfold q
  by_cases hi : i + 1 < n
  · have hs : Finset.Ioo i n = insert (i + 1) (Finset.Ioo (i + 1) n) := by
      ext l; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp)]; ring
  · have h1 : Finset.Ioo i n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have h2 : Finset.Ioo (i + 1) n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have hT : T e al lamShift ω (i + 1) = 0 := T_eq_zero_of_pred_n_le h _ (by omega)
    have hAckermannSuccLeT : cappedThreshold e al lamShift ω (i + 1) ≤ T e al lamShift ω (i + 1) := kappa_le_T _
    have hk : cappedThreshold e al lamShift ω (i + 1) = 0 := le_antisymm (by linarith) (threshold_nonneg h _)
    rw [h1, h2, Finset.sum_empty, hT, hk]; ring

theorem clamped_pred_bounds (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) :
    ω (i + 1) ≤ ThresholdIteration.shiftedProfile2 (indicatorWeight al lamShift) ω i ∧ ω i ≤ ThresholdIteration.shiftedProfile2 (indicatorWeight al lamShift) ω i ∧
      ThresholdIteration.shiftedProfile2 (indicatorWeight al lamShift) ω i - ω i ≤ max (indicatorWeight al lamShift) 0 := by
  unfold ThresholdIteration.shiftedProfile2
  split_ifs with hi
  · subst hi
    have hInitialBound := h.antitone3 (Nat.zero_le (0 + 1))
    have hm := le_max_right (indicatorWeight al lamShift) 0
    refine ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨h.antitone3 (by omega), h.antitone3 (by omega), ?_⟩
    have hs := h.hOmegaStep (i - 1)
    rw [Nat.sub_add_cancel (by omega)] at hs
    linarith

theorem upper_average_succ_eq_lower_average (i : ℕ) : scaledThreshold e al lamShift ω (i + 1) = sideLength3 e ω i := by
  simp [scaledThreshold, sideLength3, ThresholdIteration.upperThreshold2, ThresholdIteration.lowerThreshold2, ThresholdIteration.shiftedProfile2]

theorem omega_eq_zero_of_gamma_neg (h : satisfiesStageHypotheses e al lamShift ω n i₀) (hg : indicatorWeight al lamShift < 0) (i : ℕ) : ω i = 0 := by
  have hOmegaLeSucc : ∀ j, ω j ≤ ω (j + 1) := fun j => by
    have := h.hOmegaStep j
    rw [max_eq_right hg.le] at this
    linarith
  have hk : ∀ k, ω i ≤ ω (i + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (hOmegaLeSucc (i + k))
  have h1 := hk i₀
  rw [h.zero_of_ge (i + i₀) (by omega)] at h1
  linarith [h.nonneg5 i]

theorem T_antitone_and_eventually_zero (h : satisfiesStageHypotheses e al lamShift ω n i₀) :
    Antitone (T e al lamShift ω) ∧ ∀ i, n - 1 ≤ i → T e al lamShift ω i = 0 :=
  ⟨antitone_nat_of_succ_le (T_succ_le h), fun i hi => T_eq_zero_of_pred_n_le h i hi⟩

theorem parameter_upper_bound (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) : tau2 e al lamShift ω i ≤ 1 - al := by
  have hT := T_le_threshold_cap h i
  have hs : thresholdCap al lamShift ≤ 1 - al + lamShift := min_le_right _ _
  have hTauAux := h.al_le_one
  unfold tau2 cappedThreshold
  split_ifs with hc
  · linarith
  · rcases le_total (T e al lamShift ω i) lamShift with ht | ht
    · rw [min_eq_left ht]; linarith
    · rw [min_eq_right ht]; linarith

theorem average_interlacing (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) :
    sideLength3 e ω i ≤ scaledThreshold e al lamShift ω i ∧ scaledThreshold e al lamShift ω (i + 1) ≤ sideLength3 e ω i := by
  refine ⟨?_, (upper_average_succ_eq_lower_average i).le⟩
  have h1 := (clamped_pred_bounds h i).1
  unfold scaledThreshold sideLength3 ThresholdIteration.upperThreshold2 ThresholdIteration.lowerThreshold2
  exact max_le_max (by linarith) le_rfl

theorem average_gap_bounds (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) :
    scaledThreshold e al lamShift ω i - sideLength3 e ω i ≤ max (indicatorWeight al lamShift) 0 ∧ max (indicatorWeight al lamShift) 0 ≤ 1 := by
  refine ⟨?_, max_le (by unfold indicatorWeight; linarith [h.al_le_one, h.pos_twisted]) zero_le_one⟩
  obtain ⟨h1, h2, h3⟩ := clamped_pred_bounds h i
  have hs := h.hOmegaStep i
  have hm := le_max_right (indicatorWeight al lamShift) 0
  unfold scaledThreshold sideLength3 ThresholdIteration.upperThreshold2 ThresholdIteration.lowerThreshold2
  refine (pos_part_sub_le_pos_part_sub _ _).trans (max_le ?_ hm)
  linarith

theorem cumulative_bounds_and_interlacing (h : satisfiesStageHypotheses e al lamShift ω n i₀) (i : ℕ) :
    0 ≤ q e al lamShift ω n i ∧ q e al lamShift ω n i ≤ p e al lamShift ω n i ∧ p e al lamShift ω n i ≤ n ∧
      p e al lamShift ω n (i + 1) ≤ q e al lamShift ω n i := by
  have hAckermannNonneg : ∀ l, 0 ≤ cappedThreshold e al lamShift ω l := threshold_nonneg h
  have hAckermannLeT : ∀ l, cappedThreshold e al lamShift ω l ≤ T e al lamShift ω l := fun l => kappa_le_T l
  have hTauNonneg : ∀ l, 0 ≤ tau2 e al lamShift ω l := fun l => by unfold tau2; linarith [hAckermannLeT l]
  have htT : ∀ l, tau2 e al lamShift ω l ≤ T e al lamShift ω l := fun l => by unfold tau2; linarith [hAckermannNonneg l]
  have hq : ∀ l, 0 ≤ q e al lamShift ω n l := fun l =>
    add_nonneg (hAckermannNonneg l) (Finset.sum_nonneg fun m _ => add_nonneg (threshold_nonneg4 h m) (hAckermannNonneg m))
  have hTLeHalf : ∀ l, T e al lamShift ω l ≤ 1 / 2 := fun l => (T_le_threshold_cap h l).trans threshold_cap_le_half
  refine ⟨hq i, ?_, ?_, ?_⟩
  · unfold p; linarith [hTauNonneg i]
  · have hsum : ∑ l ∈ Finset.Ioo i n, (T e al lamShift ω l + cappedThreshold e al lamShift ω l) ≤ ((Finset.Ioo i n).card : ℝ) := by
      have := Finset.sum_le_card_nsmul (Finset.Ioo i n) (fun l => T e al lamShift ω l + cappedThreshold e al lamShift ω l) 1
        (fun l _ => by linarith [hTLeHalf l, hAckermannLeT l])
      simpa using this
    have hn3 := index_add_three_le h
    have hcard : ((Finset.Ioo i n).card : ℝ) + 1 ≤ n := by
      have : (Finset.Ioo i n).card + 1 ≤ n := by rw [Nat.card_Ioo]; omega
      exact_mod_cast this
    have hp : p e al lamShift ω n i = T e al lamShift ω i + ∑ l ∈ Finset.Ioo i n, (T e al lamShift ω l + cappedThreshold e al lamShift ω l) := by
      unfold p q tau2; ring
    rw [hp]; linarith [hTLeHalf i]
  · show q e al lamShift ω n (i + 1) + tau2 e al lamShift ω (i + 1) ≤ q e al lamShift ω n i
    rw [q_eq_kappa_add_T_succ_add_q_succ h i]; linarith [htT (i + 1), hAckermannNonneg i]

theorem weighted_average_sum_eq_sum_squares (h : satisfiesStageHypotheses e al lamShift ω n i₀) :
    ∑ i ∈ Finset.range n, ((2 * ω i + 1 - 2 * exceptionRateNNReal e) * sideLength3 e ω i +
        (ω i + al - lamShift - exceptionRateNNReal e) * (scaledThreshold e al lamShift ω i - sideLength3 e ω i)) =
      ∑ i ∈ Finset.range n, (scaledThreshold e al lamShift ω i ^ 2 + sideLength3 e ω i ^ 2) := by
  have hOmegaExpression : ∀ i, ((2 * ω i + 1 - 2 * exceptionRateNNReal e) * sideLength3 e ω i +
      (ω i + al - lamShift - exceptionRateNNReal e) * (scaledThreshold e al lamShift ω i - sideLength3 e ω i)) - (scaledThreshold e al lamShift ω i ^ 2 + sideLength3 e ω i ^ 2) =
      scaledThreshold e al lamShift ω (i + 1) * ((ThresholdIteration.shiftedProfile2 (indicatorWeight al lamShift) ω (i + 1) - ω (i + 1)) / 2 - indicatorWeight al lamShift / 2) -
      scaledThreshold e al lamShift ω i * ((ThresholdIteration.shiftedProfile2 (indicatorWeight al lamShift) ω i - ω i) / 2 - indicatorWeight al lamShift / 2) := by
    intro i
    have hp : ThresholdIteration.shiftedProfile2 (indicatorWeight al lamShift) ω (i + 1) = ω i := by simp [ThresholdIteration.shiftedProfile2]
    have hx2 : scaledThreshold e al lamShift ω i ^ 2 = scaledThreshold e al lamShift ω i * ((ThresholdIteration.shiftedProfile2 (indicatorWeight al lamShift) ω i + ω i) / 2 - e) := pos_part_sq_eq_mul _
    have hy2 : sideLength3 e ω i ^ 2 = sideLength3 e ω i * ((ω i + ω (i + 1)) / 2 - e) := pos_part_sq_eq_mul _
    rw [hp, hx2, hy2, upper_average_succ_eq_lower_average]
    unfold exceptionRateNNReal indicatorWeight; ring
  have hF0 : scaledThreshold e al lamShift ω 0 * ((ThresholdIteration.shiftedProfile2 (indicatorWeight al lamShift) ω 0 - ω 0) / 2 - indicatorWeight al lamShift / 2) = 0 := by
    rcases le_or_gt 0 (indicatorWeight al lamShift) with hg | hg
    · have hp0 : ThresholdIteration.shiftedProfile2 (indicatorWeight al lamShift) ω 0 = ω 0 + indicatorWeight al lamShift := by simp [ThresholdIteration.shiftedProfile2, max_eq_left hg]
      rw [hp0]; ring
    · have hb : scaledThreshold e al lamShift ω 0 = 0 := by
        have hz := omega_eq_zero_of_gamma_neg h hg
        unfold scaledThreshold ThresholdIteration.upperThreshold2 ThresholdIteration.shiftedProfile2
        rw [hz 0, max_eq_right hg.le]
        simp only [↓reduceIte]
        exact max_eq_right (by linarith [h.tPowInvPos])
      rw [hb, zero_mul]
  have hFn : scaledThreshold e al lamShift ω n * ((ThresholdIteration.shiftedProfile2 (indicatorWeight al lamShift) ω n - ω n) / 2 - indicatorWeight al lamShift / 2) = 0 := by
    have hn := index_add_three_le h
    have hb : scaledThreshold e al lamShift ω n = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [upper_average_succ_eq_lower_average]
      unfold sideLength3 ThresholdIteration.lowerThreshold2
      rw [h.zero_of_ge m (by omega), h.zero_of_ge (m + 1) (by omega)]
      exact max_eq_right (by linarith [h.tPowInvPos])
    rw [hb, zero_mul]
  have key : ∑ i ∈ Finset.range n, (((2 * ω i + 1 - 2 * exceptionRateNNReal e) * sideLength3 e ω i +
      (ω i + al - lamShift - exceptionRateNNReal e) * (scaledThreshold e al lamShift ω i - sideLength3 e ω i)) - (scaledThreshold e al lamShift ω i ^ 2 + sideLength3 e ω i ^ 2)) = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => hOmegaExpression i),
      Finset.sum_range_sub (fun i => scaledThreshold e al lamShift ω i * ((ThresholdIteration.shiftedProfile2 (indicatorWeight al lamShift) ω i - ω i) / 2 - indicatorWeight al lamShift / 2)) n]
    rw [hFn, hF0, sub_zero]
  rw [Finset.sum_sub_distrib] at key
  linarith

end ZeroEstimates.ExceptionRate
