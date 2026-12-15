/- Reading edition
Proves elementary real-power inequalities for large x, bounding 2 to the dyadic depth by
fractional powers of x and controlling negative powers, square roots and cubic factors.
-/

module

public import P.Zeta.E.EventualAsymptoticInequalities

@[expose] public section

noncomputable section

open Filter Real ZetaTheory.GridApproximation.ParameterSelection.EventualAsymptotics

namespace ZetaTheory.GridApproximation.ParameterSelection.CutParameterBounds2

theorem two_pow_depth_le_fourth_root (A c₀ x : ℝ) (hA : 0 ≤ A) (hc : 8 * A + 40 ≤ c₀) (hx : 2 ^ 11 ≤ x) :
    (2 : ℝ) ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) ≤ (x ^ c₀) ^ ((1 : ℝ) / 4) := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hg := two_pow_depth_le (2 * A + 7) x (by linarith) hx1
  rw [← rpow_mul hx0.le]
  have e : x ^ (2 * A + 7 + 3) ≤ x ^ (c₀ * (1 / 4)) := rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have e2 : x ^ (2 * A + 7 + 3) = x ^ (2 * A + 7) * x ^ 3 := by rw [rpow_add hx0, rpow_three_eq_pow_three]
  have hxLeCube : x ≤ x ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1) hx0.le)
      (by linarith : (0 : ℝ) ≤ x + 1)]
  have hp : 0 ≤ x ^ (2 * A + 7) := rpow_nonneg hx0.le _
  have hPowProductLe : (2 : ℝ) ^ 11 * x ^ (2 * A + 7) ≤ x ^ 3 * x ^ (2 * A + 7) :=
    mul_le_mul_of_nonneg_right (le_trans hx hxLeCube) hp
  calc _ ≤ (2 : ℝ) ^ 11 * x ^ (2 * A + 7) := hg
    _ ≤ x ^ 3 * x ^ (2 * A + 7) := hPowProductLe
    _ = x ^ (2 * A + 7 + 3) := by rw [e2, mul_comm]
    _ ≤ _ := e

theorem two_pow_depth_le_rpow (A x : ℝ) (hA : 0 ≤ A) (hx : 2 ^ 11 ≤ x) :
    (2 : ℝ) ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) ≤ x ^ (2 * A + 8) := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hg := two_pow_depth_le (2 * A + 7) x (by linarith) hx1
  have hp : 0 ≤ x ^ (2 * A + 7) := rpow_nonneg hx0.le _
  have e : x ^ (2 * A + 8) = x ^ (2 * A + 7) * x := by
    rw [show 2 * A + 8 = (2 * A + 7) + 1 by ring, rpow_add hx0, rpow_one]
  rw [e]
  calc _ ≤ (2 : ℝ) ^ 11 * x ^ (2 * A + 7) := hg
    _ ≤ x * x ^ (2 * A + 7) := mul_le_mul_of_nonneg_right hx hp
    _ = _ := mul_comm _ _

theorem neg_rpow_le_inv_two_pow_depth (A x : ℝ) (hA : 0 ≤ A) (hx : 2 ^ 11 ≤ x) :
    x ^ (-(2 * A + 8)) ≤ 1 / (2 : ℝ) ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
  rw [rpow_neg hx0.le, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) (two_pow_depth_le_rpow A x hA hx)

theorem neg_rpow_le_one_fiftieth (A x : ℝ) (hA : 0 ≤ A) (hx : 2 ^ 11 ≤ x) : x ^ (-(2 * A + 8)) ≤ 1 / 50 := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hx0 : (0 : ℝ) < x := by linarith
  rw [rpow_neg hx0.le, inv_eq_one_div]
  have h : x ^ (1 : ℝ) ≤ x ^ (2 * A + 8) := rpow_le_rpow_of_exponent_le hx1 (by linarith)
  rw [rpow_one] at h
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (le_trans (by norm_num) hx) h)

theorem rpow_le_pow_seven (aQ c₀ x : ℝ) (hc : |aQ| + 40 ≤ c₀) (hx : 1 ≤ x) : x ^ aQ ≤ (x ^ c₀) ^ 7 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have h7 : (x ^ c₀) ^ 7 = x ^ (c₀ * 7) := by
    rw [← rpow_mul_natCast hx0.le]; norm_num
  rw [h7]
  exact rpow_le_rpow_of_exponent_le hx (by linarith [le_abs_self aQ, abs_nonneg aQ])

theorem sqrt_rpow_le (aQ c₀ x : ℝ) (hc : |aQ| + 40 ≤ c₀) (hx : 1 ≤ x) :
    Real.sqrt (x ^ aQ) ≤ x ^ (100 * c₀) := by
  have hx0 : (0 : ℝ) < x := by linarith
  rw [sqrt_eq_rpow, ← rpow_mul hx0.le]
  exact rpow_le_rpow_of_exponent_le hx (by linarith [le_abs_self aQ, abs_nonneg aQ])

theorem mul_cube_le_rpow (c₀ x D : ℝ) (hx : 1 ≤ x) (hD : D ≤ x ^ (c₀ - 3)) : D * x ^ 3 ≤ x ^ c₀ := by
  have hx0 : (0 : ℝ) < x := by linarith
  have e : x ^ c₀ = x ^ (c₀ - 3) * x ^ 3 := by rw [← rpow_three_eq_pow_three, ← rpow_add hx0, sub_add_cancel]
  rw [e]
  exact mul_le_mul_of_nonneg_right hD (by positivity)

theorem fifty_rpow_add_one_le (x : ℝ) (hx : 1 ≤ x) (hPowNonneg : 51 ≤ x ^ (0.1 : ℝ)) : 50 * x ^ (0.9 : ℝ) + 1 ≤ x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have e : x ^ (0.9 : ℝ) * x ^ (0.1 : ℝ) = x := by rw [← rpow_add hx0]; norm_num
  have h1 : 1 ≤ x ^ (0.9 : ℝ) := one_le_rpow hx (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left hPowNonneg (by linarith : (0 : ℝ) ≤ x ^ (0.9 : ℝ))
  linarith

theorem rpow_add_one_le_pow (a x : ℝ) (c : ℕ) (hx : 2 ≤ x) (hc : |a| + 3 ≤ (c : ℝ)) : x ^ a + 1 ≤ x ^ c := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  rw [← rpow_natCast]
  have h1 : x ^ a ≤ x ^ |a| := rpow_le_rpow_of_exponent_le hx1 (le_abs_self a)
  have h2 : 1 ≤ x ^ |a| := one_le_rpow hx1 (abs_nonneg a)
  have h3 : x ^ (|a| + 1) ≤ x ^ (c : ℝ) := rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have e : x ^ (|a| + 1) = x ^ |a| * x := by rw [rpow_add hx0, rpow_one]
  have h4 : 2 * x ^ |a| ≤ x ^ |a| * x := by nlinarith
  linarith

end ZetaTheory.GridApproximation.ParameterSelection.CutParameterBounds2
