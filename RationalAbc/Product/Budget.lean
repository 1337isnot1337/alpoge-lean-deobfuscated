import RationalAbc.ProductWeights

/-!
# Budgets for a product at a given stage

The scale grows at least twelvefold between successive stages.
This keeps the sum through any stage small relative to its last term.
The product itself will spend at most one quarter of N, and a multiplier
will spend at most two thirds of N. This leaves a strict margin.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M33131 · lines 8–14
theorem stageScale_nonnegative (k s j : ℕ) : 0 ≤ stageScale k s j := by
  unfold stageScale stageCost lossRate
  split_ifs <;> positivity

private theorem stageScale_formula {k s j : ℕ} (hj : j ≠ 0) :
    stageScale k s j = 1 / (4 * stageCost k) * (lossRate k / (k : ℝ) ^ 2) ^ (s - j) := by
  simp only [stageScale, hj, ↓reduceIte]

-- Project 11 · P.M33131 · lines 31–141
section Budget
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem stageCost_pos : 0 < stageCost k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold stageCost; positivity

theorem loss_ratio_bounds :
    0 < lossRate k / (k : ℝ) ^ 2 ∧ lossRate k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hk)
  unfold lossRate
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem stageScale_succ_pos (j : ℕ) : 0 < stageScale k s (j + 1) := by
  have := stageCost_pos hk
  have := (loss_ratio_bounds hk).1
  rw [stageScale_formula j.succ_ne_zero]
  positivity

theorem stageScale_growth {j : ℕ} (hj : j < s) : 12 * stageScale k s j ≤ stageScale k s (j + 1) := by
  rcases j with _ | j
  · simpa [stageScale] using (stageScale_succ_pos (s := s) hk 0).le
  have e : stageScale k s (j + 1) =
      stageScale k s (j + 1 + 1) * (lossRate k / (k : ℝ) ^ 2) := by
    rw [stageScale_formula j.succ_ne_zero, stageScale_formula (j + 1).succ_ne_zero,
      show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
  have := mul_le_mul_of_nonneg_left (loss_ratio_bounds hk).2
    (stageScale_succ_pos (s := s) hk (j + 1)).le
  linarith

-- Earlier stages together cost no more than twice the last scale.
theorem sum_stageScale_le {j : ℕ} (hj : j ≤ s) :
    ∑ i ∈ Finset.range j, stageScale k s (i + 1) ≤ 2 * stageScale k s j := by
  induction j with
  | zero => simp [stageScale]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (by omega), stageScale_growth hk (show j < s by omega), stageScale_nonnegative k s j]

theorem stageCost_mul_scale_le (j : ℕ) : stageCost k * stageScale k s j ≤ 1 / 4 := by
  have hq := stageCost_pos hk
  obtain ⟨h0, h12⟩ := loss_ratio_bounds hk
  rw [stageScale]
  split_ifs
  · norm_num
  · have h1 : (lossRate k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ h0.le (by linarith)
    have e : stageCost k / (4 * stageCost k) = 1 / 4 := by field_simp
    rw [← mul_assoc, mul_one_div, e]
    linarith

omit hk in
theorem slack_as_ratio : slack k s = stageScale k s 1 * (lossRate k / (k : ℝ) ^ 2) / 20 := by
  rw [slack]; ring

theorem positive_slack : 0 < slack k s := by
  have := stageScale_succ_pos (s := s) hk 0
  have := (loss_ratio_bounds hk).1
  rw [slack_as_ratio]; positivity

theorem stageScale_succ_lower {j : ℕ} (hj : j < s) :
    240 * slack k s ≤ stageScale k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (loss_ratio_bounds hk).2
      (stageScale_succ_pos (s := s) hk 0).le
    rw [slack_as_ratio]
    linarith
  | succ j ih =>
    linarith [ih (by omega), stageScale_growth hk hj, stageScale_succ_pos (s := s) hk j]

-- The budget at j includes the current stage and the remaining tail.
omit hk in
theorem cumulativeWeight_step {j : ℕ} (hj : j < s) :
    cumulativeWeight k s j = cumulativeWeight k s (j + 1) + stageCost k * stageScale k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [cumulativeWeight, cumulativeWeight, e, Finset.sum_insert (by simp)]
  ring

theorem cumulativeWeight_antitone {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : cumulativeWeight k s j ≤ cumulativeWeight k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := cumulativeWeight_step (k := k) (show j < s by omega)
    have := mul_pos (stageCost_pos hk) (stageScale_succ_pos (s := s) hk j)
    linarith [ih (by omega)]

-- Apply the prefix estimate to the entire sum, including every stage.
theorem cumulativeWeight_le (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : cumulativeWeight k s j ≤ 2 / 3 := by
  refine (cumulativeWeight_antitone hk j.zero_le hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, stageScale k s i =
      ∑ i ∈ Finset.range s, stageScale k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (stageScale k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (sum_stageScale_le (s := s) hk le_rfl) (stageCost_pos hk).le
  have h5 : 1 ≤ stageCost k := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold stageCost; nlinarith
  have hfirst := le_mul_of_one_le_left (stageScale_succ_pos (s := s) hk 0).le h5
  rw [cumulativeWeight, e]
  linarith [stageCost_mul_scale_le (s := s) hk s, stageCost_mul_scale_le (s := s) hk 1,
    stageScale_succ_lower hk hs]

theorem stageSlack_step {i j : ℕ} (h : i < j) (hj : j ≤ s) :
    stageSlack k s j + 2 * slack k s ≤ stageSlack k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by
    exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (positive_slack (s := s) hk).le
  unfold stageSlack
  linarith

end Budget

end RationalAbcReading.Preliminary
