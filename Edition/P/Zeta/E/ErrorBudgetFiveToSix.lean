/- Reading edition
Shows `3 * (4 * lowDigitSum sc 5 + 20 * lowDigitSum sc 5 + 100 / ϖ) ≤
lowDigitSum sc 6` under admissibility of `sc` and `sc.T ≤ ϖ`. Warning:
`isAdmissible2` carries an archive suffix.
-/

module
public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

noncomputable section

namespace ZetaTheory.Base.LiftedBox

open ZeroEstimates ZetaTheory.PrimePowerApproximation

theorem error_budget_five_to_six (sc : InfiniteDepthScaling) (hAdmissible : isAdmissible2 sc) (ϖ : ℝ) (hϖ : sc.T ≤ ϖ) :
    3 * (4 * lowDigitSum sc 5 + 20 * lowDigitSum sc 5 + 100 / ϖ) ≤ lowDigitSum sc 6 := by
  have hTLarge : (10 : ℝ) ^ 5000 ≤ sc.T := hAdmissible.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTLarge
  set u : ℝ := sc.T ^ (1 / 729 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hTPos _
  have hPowEq : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 729) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    congr 1
    ring
  have hLowFive : lowDigitSum sc 5 = (u ^ 3)⁻¹ := by
    rw [← hPowEq, ← Real.rpow_neg hTPos.le]
    unfold lowDigitSum
    norm_num
  have hLowSix : lowDigitSum sc 6 = (u ^ 1)⁻¹ := by
    rw [← hPowEq, ← Real.rpow_neg hTPos.le]
    unfold lowDigitSum
    norm_num
  have hTEq : sc.T = u ^ 729 := by
    rw [← hPowEq]
    norm_num
  have hTwentyLeU : (20 : ℝ) ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 729 < 20 ^ 729 := pow_lt_pow_left₀ hlt hu0.le (by norm_num)
    have h2 : (20 : ℝ) ^ 729 ≤ (10 ^ 2) ^ 729 := pow_le_pow_left₀ (by norm_num) (by norm_num) 729
    have h3 : ((10 : ℝ) ^ 2) ^ 729 < 10 ^ 5000 := by
      rw [← pow_mul]
      exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
    have hAbsurd : sc.T < sc.T :=
      calc sc.T = u ^ 729 := hTEq
        _ < 20 ^ 729 := h1
        _ ≤ (10 ^ 2) ^ 729 := h2
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := hTLarge
    exact lt_irrefl _ hAbsurd
  have hu3 : u ^ 3 ≤ ϖ := by
    refine le_trans ?_ hϖ
    rw [hTEq]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hUCubePos : 0 < u ^ 3 := by positivity
  have hDivLe : 100 / ϖ ≤ 100 * (u ^ 3)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hUCubePos hu3) (by norm_num)
  have hu2 : (400 : ℝ) ≤ u ^ 2 := by nlinarith
  have hInvLe : (u ^ 2)⁻¹ ≤ (400 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hu2
  have hx : 372 * (u ^ 3)⁻¹ ≤ (u ^ 1)⁻¹ := by
    have e1 : 372 * (u ^ 3)⁻¹ = (372 * (u ^ 2)⁻¹) * (u ^ 1)⁻¹ := by
      rw [show u ^ 3 = u ^ 2 * u ^ 1 by ring, mul_inv]
      ring
    rw [e1]
    have hInvUSqBound : 372 * (u ^ 2)⁻¹ ≤ 1 := by
      have : (372 : ℝ) * (400 : ℝ)⁻¹ ≤ 1 := by norm_num
      nlinarith
    calc (372 * (u ^ 2)⁻¹) * (u ^ 1)⁻¹ ≤ 1 * (u ^ 1)⁻¹ :=
          mul_le_mul_of_nonneg_right hInvUSqBound (by positivity)
      _ = (u ^ 1)⁻¹ := one_mul _
  rw [hLowFive, hLowSix]
  linarith

end ZetaTheory.Base.LiftedBox
