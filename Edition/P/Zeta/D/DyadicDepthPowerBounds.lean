/- Reading edition
Shows a dyadic depth parameter built from (2A+7)·log2x is at least 10, and that 2 raised
to it lies between 2¹⁰·x^(2A+7) and 2¹¹·x^(2A+7).
-/

module

public import P.Zeta.F.FinitePlaceScalesAndUniformBound

@[expose] public section

noncomputable section

namespace ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le

open ZetaTheory ZetaTheory.GridApproximation

theorem ten_le_dyadicDepth (A x : ℝ) : 10 ≤ binaryPrecision A x := by
  unfold binaryPrecision; omega

theorem two_rpow_mul_logb_eq_rpow {A x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ ((2 * A + 7) * Real.logb 2 x) = x ^ (2 * A + 7) := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx]

theorem pow_dyadicDepth_lower {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    2 ^ 10 * x ^ (2 * A + 7) ≤ (2 : ℝ) ^ binaryPrecision A x := by
  have hy : 0 ≤ (2 * A + 7) * Real.logb 2 x :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hx)
  have h1 : x ^ (2 * A + 7) ≤ (2 : ℝ) ^ (⌈(2 * A + 7) * Real.logb 2 x⌉₊ : ℝ) := by
    rw [← two_rpow_mul_logb_eq_rpow (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h1
  unfold binaryPrecision
  rw [pow_add]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) ⌈(2 * A + 7) * Real.logb 2 x⌉₊]

theorem pow_dyadicDepth_upper {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    (2 : ℝ) ^ binaryPrecision A x ≤ 2 ^ 11 * x ^ (2 * A + 7) := by
  have hy : 0 ≤ (2 * A + 7) * Real.logb 2 x :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hx)
  have h1 : (2 : ℝ) ^ (⌈(2 * A + 7) * Real.logb 2 x⌉₊ : ℝ) ≤ 2 * x ^ (2 * A + 7) := by
    rw [← two_rpow_mul_logb_eq_rpow (by linarith)]
    calc (2 : ℝ) ^ (⌈(2 * A + 7) * Real.logb 2 x⌉₊ : ℝ) ≤ (2 : ℝ) ^ ((2 * A + 7) * Real.logb 2 x + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hy).le
      _ = 2 * (2 : ℝ) ^ ((2 * A + 7) * Real.logb 2 x) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
  rw [Real.rpow_natCast] at h1
  unfold binaryPrecision
  rw [pow_add]
  have : (2 : ℝ) ^ 11 = 2 * 2 ^ 10 := by norm_num
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) 10]

theorem dyadicDepth_le_log_bound {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    (binaryPrecision A x : ℝ) ≤ (2 * A + 7) * Real.logb 2 x + 11 := by
  have hy : 0 ≤ (2 * A + 7) * Real.logb 2 x :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hx)
  unfold binaryPrecision
  push_cast
  linarith [Nat.ceil_lt_add_one hy]

end ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le
