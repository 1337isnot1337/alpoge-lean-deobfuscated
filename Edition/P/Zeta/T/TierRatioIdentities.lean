/- Reading edition
Records that the tier ratio is at most one and expresses m−k and 4m+k as 5m times the
ratio and its complement, plus comparisons of low-digit sums.
-/

module

public import P.Zeta.T.TieredSupplyProfiles

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply.SupplyStepAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem tierRatio_identities {m k d : ℕ} (hKAddSuccDEqM : k + (d + 1) = m) :
    tierRatio m k ≤ 1 ∧ ((m - k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * tierRatio m k ∧
      ((4 * m + k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * (1 - tierRatio m k) := by
  have hm : (0 : ℝ≥0) < 5 * m := mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < m))
  have h2 : ((m - k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * tierRatio m k := by
    unfold tierRatio
    first
    | (rw [mul_div_assoc', mul_div_cancel_left₀ _ hm.ne'])
    | (field_simp)
    | (rw [mul_div_cancel₀ _ hm.ne'])
  refine ⟨?_, h2, ?_⟩
  · unfold tierRatio
    rw [div_le_one hm]
    exact_mod_cast (by omega : m - k ≤ 5 * m)
  · rw [mul_tsub, mul_one, ← h2]
    refine eq_tsub_of_add_eq ?_
    have h4 : 4 * m + k + (m - k) = 5 * m := by omega
    exact_mod_cast h4

theorem low_digit_sum_bounds {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) :
    PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 6 ∧ 2 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 6 ∧ 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
  obtain ⟨hTBig, -, -⟩ := hT
  have hFourLeT : (4 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hTBig
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hFourLeT
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT
  unfold PrimePowerApproximation.lowDigitSum
  refine ⟨Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num), ?_, Real.rpow_nonneg hTPos.le _⟩
  have hs : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by linarith only [hFourLeT])).2 (by linarith only [hFourLeT])
  have h1 : (2 : ℝ) ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 6) :=
    le_trans hs (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
  have h2 : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = sc.T ^ (1 - (1 / 3 : ℝ) ^ 6) / sc.T := by
    rw [← Real.rpow_sub_one hTPos.ne']
    congr 1
    ring
  rw [h2]
  exact div_le_div_of_nonneg_right h1 hTPos.le

end ZetaTheory.BlockIndex3.Supply.SupplyStepAssembly
