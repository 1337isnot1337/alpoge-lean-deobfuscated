/- Reading edition
Shows that a sufficiently large dyadic exponent still satisfies logarithmic and linear
lower bounds after subtracting 3606 times n.
-/

module
public import P.Zeta.S.ShiftedProfileStageDefinitions

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound.PowerEstimates4

theorem dyadic_exponent_remainder_bounds {n eq₁ G : ℕ} {C₂ coeff10 X : ℝ} (hC₂ : 0 ≤ C₂) (hCNonneg9 : 0 ≤ coeff10) (hL : 700 ≤ Real.log n)
    (h1 : (C₂ + 4 + 2 * coeff10) * n * Real.log n ≤ eq₁ * Real.log 2) (hXPos4 : 0 < X)
    (hX : X ≤ Real.exp 1 * (n : ℝ) ^ coeff10) (hG : (G : ℝ) + 1 ≤ C₂ * Real.log n + 2) :
    eq₁ - 3 * (1200 * n) - 6 * n + 3 * (1200 * n) + 6 * n ≤ eq₁ ∧
      (n : ℝ) * Real.log (8 * X) + n ≤ ((eq₁ - 3 * (1200 * n) - 6 * n : ℕ) : ℝ) * Real.log 2 ∧
      6 * n + (G + 1) * n + 2 * n ≤ eq₁ - 3 * (1200 * n) - 6 * n ∧ n ≤ eq₁ := by
  have hLogTwoLower := Real.log_two_gt_d9
  have hLogTwoUpper := Real.log_two_lt_d9
  have hLogTwoPos : 0 < Real.log 2 := by linarith
  have hnpos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hL; linarith
    · exact_mod_cast h
  have hnNonneg : (0 : ℝ) ≤ n := hnpos.le
  have hnMulLogTwoLe : (n : ℝ) * Real.log 2 ≤ n * 0.6931471808 := mul_le_mul_of_nonneg_left hLogTwoUpper.le hnNonneg
  have hnMulLogNNonneg : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg hnNonneg (by linarith)
  have hNLogLower : 700 * (n : ℝ) ≤ n * Real.log n := by nlinarith
  have hCTwoNLogNonneg : 0 ≤ C₂ * (n * Real.log n) := mul_nonneg hC₂ hnMulLogNNonneg
  have hEpsNLogNonneg : 0 ≤ coeff10 * (n * Real.log n) := mul_nonneg hCNonneg9 hnMulLogNNonneg
  have e1 : (C₂ + 4 + 2 * coeff10) * n * Real.log n = C₂ * (n * Real.log n) + 4 * (n * Real.log n) +
      2 * (coeff10 * (n * Real.log n)) := by ring
  have hA : (C₂ * (n * Real.log n) + 4000 * n) * Real.log 2 ≤ eq₁ * Real.log 2 := by
    have t1 : C₂ * (n * Real.log n) * Real.log 2 ≤ C₂ * (n * Real.log n) :=
      mul_le_of_le_one_right hCTwoNLogNonneg (by linarith)
    nlinarith
  have hA' : C₂ * (n * Real.log n) + 4000 * n ≤ eq₁ := le_of_mul_le_mul_right hA hLogTwoPos
  have hN : 3 * (1200 * n) + 6 * n ≤ eq₁ := by
    have : ((3 * (1200 * n) + 6 * n : ℕ) : ℝ) ≤ eq₁ := by push_cast; linarith
    exact_mod_cast this
  have hcast : ((eq₁ - 3 * (1200 * n) - 6 * n : ℕ) : ℝ) = eq₁ - 3606 * n := by
    rw [Nat.sub_sub, Nat.cast_sub hN]; push_cast; ring
  refine ⟨by omega, ?_, ?_, by omega⟩
  · rw [hcast]
    have hLogXUpper : Real.log X ≤ 1 + coeff10 * Real.log n := by
      have h := Real.log_le_log hXPos4 hX
      rwa [Real.log_mul (Real.exp_pos 1).ne' (Real.rpow_pos_of_pos hnpos _).ne', Real.log_exp,
        Real.log_rpow hnpos] at h
    have hLogEightMulX : Real.log (8 * X) = 3 * Real.log 2 + Real.log X := by
      rw [Real.log_mul (by norm_num) hXPos4.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    rw [hLogEightMulX]
    have hnMulBound := mul_le_mul_of_nonneg_left hLogXUpper hnNonneg
    nlinarith
  · have : ((6 * n + (G + 1) * n + 2 * n : ℕ) : ℝ) ≤ ((eq₁ - 3 * (1200 * n) - 6 * n : ℕ) : ℝ) := by
      rw [hcast]; push_cast
      have hGAddOneMulNLe : ((G : ℝ) + 1) * n ≤ (C₂ * Real.log n + 2) * n := mul_le_mul_of_nonneg_right hG hnNonneg
      nlinarith
    exact_mod_cast this

end ZetaTheory.SieveParams.towerOutputBound.PowerEstimates4
