/- Reading edition
Establishes positivity and geometric growth of stage scales, bounds their partial sums and
tail budgets, and quantifies the separation between stage margins.
-/

import P.ExplicitBounds.P.PrimeDefectBoundStatements

section

noncomputable section
namespace ArithBounds.PrimeDefectBounds

theorem stageScale_nonneg (k s j : ℕ) : 0 ≤ stageScale k s j := by
  unfold stageScale degreeFactor errorScale
  split_ifs <;> positivity

private theorem stageScale_of_ne_zero {k s j : ℕ} (hj : j ≠ 0) :
    stageScale k s j = 1 / (4 * degreeFactor k) * (errorScale k / (k : ℝ) ^ 2) ^ (s - j) := by
  simp only [stageScale, hj, ↓reduceIte]

theorem errorScale_nonneg (k : ℕ) : 0 ≤ errorScale k := by
  unfold errorScale; positivity

theorem errorScale_pos {k : ℕ} (hk : 1 ≤ k) : 0 < errorScale k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold errorScale; positivity

section PrimeDefects
variable {ι κ φ : Type} {n s k : ℕ}

theorem defectDepth_le (hn : 0 < n) (l : PrimeDefects ι κ φ s) : defectDepth ι κ φ n s l ≤ n := by
  unfold defectDepth; split <;> omega

end PrimeDefects

section AuxiliaryParameterEstimates
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem degreeFactor_pos : 0 < degreeFactor k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold degreeFactor; positivity

theorem scale_ratio_bounds :
    0 < errorScale k / (k : ℝ) ^ 2 ∧ errorScale k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hk)
  unfold errorScale
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem stageScale_succ_pos (j : ℕ) : 0 < stageScale k s (j + 1) := by
  have := degreeFactor_pos hk
  have := (scale_ratio_bounds hk).1
  rw [stageScale_of_ne_zero j.succ_ne_zero]
  positivity

theorem twelve_mul_stageScale_le_succ {j : ℕ} (hj : j < s) : 12 * stageScale k s j ≤ stageScale k s (j + 1) := by
  rcases j with _ | j
  · simpa [stageScale] using (stageScale_succ_pos (s := s) hk 0).le
  have e : stageScale k s (j + 1) =
      stageScale k s (j + 1 + 1) * (errorScale k / (k : ℝ) ^ 2) := by
    rw [stageScale_of_ne_zero j.succ_ne_zero, stageScale_of_ne_zero (j + 1).succ_ne_zero,
      show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
  have := mul_le_mul_of_nonneg_left (scale_ratio_bounds hk).2
    (stageScale_succ_pos (s := s) hk (j + 1)).le
  linarith

theorem sum_stageScale_le_twice {j : ℕ} (hj : j ≤ s) :
    ∑ i ∈ Finset.range j, stageScale k s (i + 1) ≤ 2 * stageScale k s j := by
  induction j with
  | zero => simp [stageScale]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (by omega), twelve_mul_stageScale_le_succ hk (show j < s by omega), stageScale_nonneg k s j]

theorem degreeFactor_mul_stageScale_le_quarter (j : ℕ) : degreeFactor k * stageScale k s j ≤ 1 / 4 := by
  have hq := degreeFactor_pos hk
  obtain ⟨h0, h12⟩ := scale_ratio_bounds hk
  rw [stageScale]
  split_ifs
  · norm_num
  · have h1 : (errorScale k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ h0.le (by linarith)
    have e : degreeFactor k / (4 * degreeFactor k) = 1 / 4 := by field_simp
    rw [← mul_assoc, mul_one_div, e]
    linarith

theorem baseMargin_eq_scale_mul_ratio : baseMargin k s = stageScale k s 1 * (errorScale k / (k : ℝ) ^ 2) / 20 := by
  rw [baseMargin]; ring

theorem baseMargin_pos : 0 < baseMargin k s := by
  have := stageScale_succ_pos (s := s) hk 0
  have := (scale_ratio_bounds hk).1
  rw [baseMargin_eq_scale_mul_ratio hk]; positivity

theorem baseMargin_mul_240_le_stageScale {j : ℕ} (hj : j < s) :
    240 * baseMargin k s ≤ stageScale k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (scale_ratio_bounds hk).2
      (stageScale_succ_pos (s := s) hk 0).le
    rw [baseMargin_eq_scale_mul_ratio hk]
    linarith
  | succ j ih =>
    linarith [ih (by omega), twelve_mul_stageScale_le_succ hk hj, stageScale_succ_pos (s := s) hk j]

omit hk in
theorem tailBudget_eq_succ_add {j : ℕ} (hj : j < s) :
    tailBudget k s j = tailBudget k s (j + 1) + degreeFactor k * stageScale k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [tailBudget, tailBudget, e, Finset.sum_insert (by simp)]
  ring

theorem tailBudget_antitone {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : tailBudget k s j ≤ tailBudget k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := tailBudget_eq_succ_add (k := k) (show j < s by omega)
    have := mul_pos (degreeFactor_pos hk) (stageScale_succ_pos (s := s) hk j)
    linarith [ih (by omega)]

theorem tailBudget_le_two_thirds (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : tailBudget k s j ≤ 2 / 3 := by
  refine (tailBudget_antitone hk j.zero_le hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, stageScale k s i =
      ∑ i ∈ Finset.range s, stageScale k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (stageScale k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (sum_stageScale_le_twice (s := s) hk le_rfl) (degreeFactor_pos hk).le
  have h5 : 1 ≤ degreeFactor k := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold degreeFactor; nlinarith
  have hLeMul := le_mul_of_one_le_left (stageScale_succ_pos (s := s) hk 0).le h5
  rw [tailBudget, e]
  linarith [degreeFactor_mul_stageScale_le_quarter (s := s) hk s, degreeFactor_mul_stageScale_le_quarter (s := s) hk 1,
    baseMargin_mul_240_le_stageScale hk hs]

theorem stageMargin_gap {i j : ℕ} (h : i < j) (hj : j ≤ s) :
    stageMargin k s j + 2 * baseMargin k s ≤ stageMargin k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by
    exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (baseMargin_pos (s := s) hk).le
  unfold stageMargin
  linarith

end AuxiliaryParameterEstimates

end ArithBounds.PrimeDefectBounds
