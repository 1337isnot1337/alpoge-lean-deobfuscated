/- Reading edition
Proves eventual inequalities as x → ∞ comparing constants and log powers with powers of x,
and bounds the dyadic depth and logarithms of ceilings explicitly.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

noncomputable section

open Filter Real

namespace ZetaTheory.GridApproximation.ParameterSelection.EventualAsymptotics

theorem eventually_le_rpow (K r : ℝ) (hr : 0 < r) : ∀ᶠ x : ℝ in atTop, K ≤ x ^ r :=
  (tendsto_rpow_atTop hr).eventually_ge_atTop K

theorem eventually_mul_log_le_rpow2 (K r : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, K * log x ≤ x ^ r := by
  have hc : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop hr).def hc, eventually_ge_atTop (1 : ℝ)] with x hx h1
  have hl : 0 ≤ log x := log_nonneg h1
  have hp : 0 ≤ x ^ r := rpow_nonneg (by linarith) r
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp] at hx
  have hK : K * log x ≤ |K| * log x := mul_le_mul_of_nonneg_right (le_abs_self K) hl
  have hMulLog2 : |K| * log x ≤ |K| * (1 / (|K| + 1) * x ^ r) :=
    mul_le_mul_of_nonneg_left hx (abs_nonneg K)
  have hq : |K| / (|K| + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h2 : |K| * (1 / (|K| + 1) * x ^ r) ≤ x ^ r := by
    rw [← mul_assoc, mul_one_div]
    calc |K| / (|K| + 1) * x ^ r ≤ 1 * x ^ r := mul_le_mul_of_nonneg_right hq hp
      _ = x ^ r := one_mul _
  linarith

theorem eventually_mul_log_pow_le (K : ℝ) (k : ℕ) : ∀ᶠ x : ℝ in atTop, K * log x ^ k ≤ x := by
  have hc : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  filter_upwards [(isLittleO_pow_log_id_atTop (n := k)).def hc, eventually_ge_atTop (1 : ℝ)]
    with x hx h1
  have hl : 0 ≤ log x ^ k := pow_nonneg (log_nonneg h1) k
  have hp : (0 : ℝ) ≤ x := by linarith
  simp only [id] at hx
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp] at hx
  have hK : K * log x ^ k ≤ |K| * log x ^ k := mul_le_mul_of_nonneg_right (le_abs_self K) hl
  have hMulLog2 : |K| * log x ^ k ≤ |K| * (1 / (|K| + 1) * x) :=
    mul_le_mul_of_nonneg_left hx (abs_nonneg K)
  have hq : |K| / (|K| + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h2 : |K| * (1 / (|K| + 1) * x) ≤ x := by
    rw [← mul_assoc, mul_one_div]
    calc |K| / (|K| + 1) * x ≤ 1 * x := mul_le_mul_of_nonneg_right hq hp
      _ = x := one_mul _
  linarith

theorem eventually_quadratic_log_le_cube (a b c : ℝ) :
    ∀ᶠ x : ℝ in atTop, a * log x ^ 2 + b * log x + c ≤ log x ^ 3 := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop (|a| + |b| + |c| + 1)] with x hx
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  set t := log x
  have hTGeOne : 1 ≤ t := by linarith
  have hTNonneg : 0 ≤ t := by linarith
  have h2 : t ≤ t ^ 2 := by nlinarith
  have h1 : 1 ≤ t ^ 2 := by nlinarith
  have hATerm : a * t ^ 2 ≤ |a| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)
  have hBTerm : b * t ≤ |b| * t ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self b) hTNonneg) (mul_le_mul_of_nonneg_left h2 hb)
  have hCTerm : c ≤ |c| * t ^ 2 := le_trans (le_abs_self c) (by nlinarith)
  have hSumLeCube : (|a| + |b| + |c| + 1) * t ^ 2 ≤ t ^ 3 := by
    have := mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ t ^ 2)
    calc (|a| + |b| + |c| + 1) * t ^ 2 ≤ t * t ^ 2 := this
      _ = t ^ 3 := by ring
  nlinarith

theorem depth_le_logb_add (P x : ℝ) (hP : 0 ≤ P) (hx : 1 ≤ x) :
    ((⌈P * logb 2 x⌉₊ + 10 : ℕ) : ℝ) ≤ P * logb 2 x + 11 := by
  have h0 : 0 ≤ P * logb 2 x := mul_nonneg hP (logb_nonneg (by norm_num) hx)
  have := Nat.ceil_lt_add_one h0
  push_cast
  linarith

theorem depth_le_log_div_add (P x : ℝ) (hP : 0 ≤ P) (hx : 1 ≤ x) :
    ((⌈P * logb 2 x⌉₊ + 10 : ℕ) : ℝ) ≤ P / log 2 * log x + 11 := by
  have h := depth_le_logb_add P x hP hx
  rw [← log_div_log] at h
  calc _ ≤ P * (log x / log 2) + 11 := h
    _ = P / log 2 * log x + 11 := by ring

theorem two_pow_depth_le (P x : ℝ) (hP : 0 ≤ P) (hx : 1 ≤ x) :
    (2 : ℝ) ^ (⌈P * logb 2 x⌉₊ + 10) ≤ 2 ^ 11 * x ^ P := by
  have hx0 : 0 < x := by linarith
  have h := depth_le_logb_add P x hP hx
  have hRpowEleven : (2 : ℝ) ^ (11 : ℝ) = 2 ^ 11 := by exact_mod_cast rpow_natCast (2 : ℝ) 11
  calc (2 : ℝ) ^ (⌈P * logb 2 x⌉₊ + 10)
      = (2 : ℝ) ^ (((⌈P * logb 2 x⌉₊ + 10 : ℕ)) : ℝ) := (rpow_natCast 2 _).symm
    _ ≤ (2 : ℝ) ^ (P * logb 2 x + 11) := rpow_le_rpow_of_exponent_le (by norm_num) h
    _ = 2 ^ 11 * x ^ P := by
      rw [rpow_add (by norm_num), mul_comm P, rpow_mul (by norm_num),
        rpow_logb (by norm_num) (by norm_num) hx0, hRpowEleven, mul_comm]

theorem log_nat_ceil_le_log_two_add (y : ℝ) (hy : 1 ≤ y) : log (⌈y⌉₊ : ℝ) ≤ log 2 + log y := by
  have h2 : (⌈y⌉₊ : ℝ) ≤ 2 * y := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ y by linarith)
    linarith
  have hpos : (0 : ℝ) < ⌈y⌉₊ := lt_of_lt_of_le (by linarith) (Nat.le_ceil y)
  rw [← log_mul (by norm_num) (by linarith)]
  exact log_le_log hpos h2

theorem log_ceil_nonneg (y : ℝ) (hy : 1 ≤ y) : 0 ≤ log (⌈y⌉₊ : ℝ) :=
  log_nonneg (le_trans hy (Nat.le_ceil y))

theorem rpow_three_eq_pow_three (x : ℝ) : x ^ (3 : ℝ) = x ^ 3 := by
  exact_mod_cast rpow_natCast x 3

end ZetaTheory.GridApproximation.ParameterSelection.EventualAsymptotics
