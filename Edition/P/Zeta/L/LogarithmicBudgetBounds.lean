/- Reading edition
Bounds logarithms of ceiling-rounded moduli against x³ and a linear-in-n budget, and
controls linear combinations of logarithmic heights by x² or x^c0.
-/

module

public import P.Zeta.E.EventualAsymptoticInequalities

@[expose] public section

noncomputable section

open Filter Real ZetaTheory.GridApproximation.ParameterSelection.EventualAsymptotics

namespace ZetaTheory.GridApproximation.ParameterSelection.LogBudgetBounds

theorem dyadic_card_mul_le_rpow (A aQ c₀ x : ℝ) (d n K : ℕ) (hA : 0 ≤ A) (hx : 1 ≤ x) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.9 : ℝ)) (hK : (K : ℝ) ≤ x ^ aQ)
    (hC : (2 ^ 23 * 51 * d : ℝ) ≤ x ^ (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)))) :
    ((K * (50 * n + 1) * 2 ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) * d : ℕ) : ℝ) *
      2 ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10 + 1) ≤ x ^ c₀ := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hG := two_pow_depth_le (2 * A + 7) x (by linarith) hx
  set g := ⌈(2 * A + 7) * logb 2 x⌉₊ + 10 with hg
  have hn' : (50 * (n : ℝ) + 1) ≤ 51 * x ^ (0.9 : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have p1 : 0 ≤ x ^ aQ := rpow_nonneg hx0.le _
  have p2 : 0 ≤ x ^ (0.9 : ℝ) := rpow_nonneg hx0.le _
  have hxPowNonneg : 0 ≤ x ^ (2 * A + 7) := rpow_nonneg hx0.le _
  have hTwoPowNonneg : (0 : ℝ) ≤ 2 ^ g := by positivity
  have s1 : (K : ℝ) * (50 * n + 1) ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) :=
    mul_le_mul hK hn' (by positivity) p1
  have s2 : (K : ℝ) * (50 * n + 1) * 2 ^ g ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) :=
    mul_le_mul s1 hG hTwoPowNonneg (mul_nonneg p1 (by positivity))
  have hProdLe : (K : ℝ) * (50 * n + 1) * 2 ^ g * d ≤
      x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d :=
    mul_le_mul_of_nonneg_right s2 (by positivity)
  have hFullProdLe : (K : ℝ) * (50 * n + 1) * 2 ^ g * d * (2 * 2 ^ g) ≤
      x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d * (2 * (2 ^ 11 * x ^ (2 * A + 7))) :=
    mul_le_mul hProdLe (by linarith) (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg p1 (by positivity)) (by positivity)) (by positivity))
  have e : x ^ aQ * x ^ (0.9 : ℝ) * x ^ (2 * A + 7) * x ^ (2 * A + 7) =
      x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := by
    rw [rpow_add hx0 (aQ + 0.9 + (2 * A + 7)), rpow_add hx0 (aQ + 0.9), rpow_add hx0 aQ]
  have hxSumPowNonneg : 0 ≤ x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := rpow_nonneg hx0.le _
  push_cast
  calc (K : ℝ) * (50 * n + 1) * 2 ^ g * d * 2 ^ (g + 1)
      = (K : ℝ) * (50 * n + 1) * 2 ^ g * d * (2 * 2 ^ g) := by ring
    _ ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d *
        (2 * (2 ^ 11 * x ^ (2 * A + 7))) := hFullProdLe
    _ = (2 ^ 23 * 51 * d) * (x ^ aQ * x ^ (0.9 : ℝ) * x ^ (2 * A + 7) * x ^ (2 * A + 7)) := by ring
    _ ≤ x ^ (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7))) *
        x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := by
      rw [e]; exact mul_le_mul_of_nonneg_right hC hxSumPowNonneg
    _ = x ^ c₀ := by rw [← rpow_add hx0, sub_add_cancel]

theorem log_budget_bounds (A c₀ heightBound13 x lq : ℝ) (n : ℕ) (hA : 0 ≤ A) (hc : 0 ≤ c₀) (hx : 1 ≤ x) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.9 : ℝ)) (hlq : lq ≤ 2 * x ^ 2)
    (hQuadraticForm : 40 * ((2 * A + 7) / log 2) * c₀ * log x ^ 2 +
      (2 * ((2 * A + 7) / log 2) * log 2 + 500 * c₀) * log x + 24 * log 2 ≤ log x ^ 3)
    (hLogCubeLe2 : 1 * log x ^ 3 ≤ x) (hXLower4 : 100 * log (max heightBound13 4) + 4 ≤ x) :
    lq + (2 * ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
        2 * log (⌈max heightBound13 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ)) ≤ x ^ 3 ∧
      2 * ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
          2 * log (⌈max heightBound13 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
        (100 * log (max heightBound13 4) + 1) * n + log x ^ 3 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 ≤ log x := log_nonneg hx
  have hFourLeMax : (4 : ℝ) ≤ max heightBound13 4 := le_max_right _ _
  have hLogMaxPos : 0 < log (max heightBound13 4) := log_pos (by linarith)
  have hS : 1 ≤ x ^ c₀ := one_le_rpow hx hc
  have hy1 : 1 ≤ (x ^ c₀) ^ 20 := one_le_pow₀ hS
  have hOneLeMaxPow : 1 ≤ max heightBound13 4 ^ (50 * n) := one_le_pow₀ (by linarith)
  have hy2 : 1 ≤ max heightBound13 4 ^ (50 * n) * (x ^ c₀) ^ 30 :=
    one_le_mul_of_one_le_of_one_le hOneLeMaxPow (one_le_pow₀ hS)
  have hLogCeilLe : log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) ≤ log 2 + 20 * c₀ * log x := by
    have := log_nat_ceil_le_log_two_add _ hy1
    rw [Real.log_pow, log_rpow hx0] at this
    push_cast at this
    linarith
  have hLogCeilY := log_ceil_nonneg _ hy1
  have hLogCeilProdLe : log (⌈max heightBound13 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
      log 2 + 50 * n * log (max heightBound13 4) + 30 * c₀ * log x := by
    have := log_nat_ceil_le_log_two_add _ hy2
    rw [log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, log_rpow hx0] at this
    push_cast at this
    linarith
  have hg := depth_le_log_div_add (2 * A + 7) x (by linarith) hx
  set u := (2 * A + 7) / log 2 with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (log_nonneg one_le_two)
  set g : ℝ := ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) with hgDef
  have prod : g * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) ≤ (u * log x + 11) * (log 2 + 20 * c₀ * log x) :=
    mul_le_mul hg hLogCeilLe hLogCeilY (by positivity)
  have expand : 2 * ((u * log x + 11) * (log 2 + 20 * c₀ * log x)) =
      40 * u * c₀ * log x ^ 2 + (2 * u * log 2 + 440 * c₀) * log x + 22 * log 2 := by ring
  have hOneLeN : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsum : 2 * g * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
      2 * log (⌈max heightBound13 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
      (100 * log (max heightBound13 4) + 1) * n + log x ^ 3 := by
    nlinarith
  refine ⟨?_, hsum⟩
  have hxPowLeX : x ^ (0.9 : ℝ) ≤ x := by
    have := rpow_le_rpow_of_exponent_le hx (show (0.9 : ℝ) ≤ 1 by norm_num)
    rwa [rpow_one] at this
  have hnx : (100 * log (max heightBound13 4) + 1) * n ≤ (100 * log (max heightBound13 4) + 1) * x :=
    mul_le_mul_of_nonneg_left (le_trans hn hxPowLeX) (by linarith)
  have hx2 : (100 * log (max heightBound13 4) + 2) * x ≤ (100 * log (max heightBound13 4) + 2) * x ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hx3 : (100 * log (max heightBound13 4) + 4) * x ^ 2 ≤ x * x ^ 2 :=
    mul_le_mul_of_nonneg_right hXLower4 (by positivity)
  have hxCubeEq : x * x ^ 2 = x ^ 3 := by ring
  linarith

theorem mul_add_log_le_sq (B c₀ x logSize2 : ℝ) (k : ℕ) (hx : 2 ≤ x) (hLogSizeLe : logSize2 ≤ B * log x) (hk : (k : ℝ) ≤ x + 1)
    (hB : 4 * |B| * log x ≤ x) (hc : 160 * c₀ * log x ≤ x) :
    k * logSize2 + 80 * c₀ * log x ≤ x ^ 2 := by
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have hKNonneg14 : (0 : ℝ) ≤ k := by positivity
  have h1 : logSize2 ≤ |B| * log x := le_trans hLogSizeLe (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  have hAbsLogNonneg3 : 0 ≤ |B| * log x := mul_nonneg (abs_nonneg B) hL
  have h2 : (k : ℝ) * logSize2 ≤ k * (|B| * log x) := mul_le_mul_of_nonneg_left h1 hKNonneg14
  have h3 : (k : ℝ) * (|B| * log x) ≤ (x + 1) * (|B| * log x) := mul_le_mul_of_nonneg_right hk hAbsLogNonneg3
  have h4 : (x + 1) * (4 * |B| * log x) ≤ (x + 1) * x := mul_le_mul_of_nonneg_left hB (by linarith)
  nlinarith

theorem two_log_height_le_rpow (B c₀ x logHeight4 : ℝ) (hx : 1 ≤ x) (hlh : logHeight4 ≤ B * log x)
    (h : (2 * |B| + 100 * c₀) * log x ≤ x ^ c₀) : 2 * logHeight4 + 100 * c₀ * log x ≤ x ^ c₀ := by
  have hL : 0 ≤ log x := log_nonneg hx
  have h1 : logHeight4 ≤ |B| * log x := le_trans hlh (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  nlinarith

theorem linear_log_combo_le_sq (B x logSize2 logHeight4 logSecond : ℝ) (cutBoxAtSix repeatCount k : ℕ) (hx : 2 ≤ x) (hLogSizeLe : logSize2 ≤ B * log x)
    (hlh : logHeight4 ≤ B * log x) (hBasicLe6 : logSecond ≤ B * log x) (hk : (k : ℝ) ≤ x + 1)
    (hB : 4 * |B| * log x ≤ x) (hIndexJ : 2 * ((repeatCount : ℝ) * ((cutBoxAtSix : ℝ) + 2)) * |B| * log x ≤ x) :
    k * logSize2 + repeatCount * (logHeight4 + (cutBoxAtSix + 1) * logSecond) ≤ x ^ 2 := by
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have hKNonneg14 : (0 : ℝ) ≤ k := by positivity
  have hFactorNonneg : (0 : ℝ) ≤ repeatCount := by positivity
  have hShiftNonneg : (0 : ℝ) ≤ (cutBoxAtSix : ℝ) + 1 := by positivity
  have hAbsLogNonneg3 : 0 ≤ |B| * log x := mul_nonneg (abs_nonneg B) hL
  have up : ∀ y : ℝ, y ≤ B * log x → y ≤ |B| * log x := fun y hy =>
    le_trans hy (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  have h2 : (k : ℝ) * logSize2 ≤ k * (|B| * log x) := mul_le_mul_of_nonneg_left (up _ hLogSizeLe) hKNonneg14
  have h3 : (k : ℝ) * (|B| * log x) ≤ (x + 1) * (|B| * log x) := mul_le_mul_of_nonneg_right hk hAbsLogNonneg3
  have h4 : (x + 1) * (4 * |B| * log x) ≤ (x + 1) * x := mul_le_mul_of_nonneg_left hB (by linarith)
  have h5 : logHeight4 + (cutBoxAtSix + 1) * logSecond ≤ |B| * log x + (cutBoxAtSix + 1) * (|B| * log x) :=
    add_le_add (up _ hlh) (mul_le_mul_of_nonneg_left (up _ hBasicLe6) hShiftNonneg)
  have hWeightedSumLe : (repeatCount : ℝ) * (logHeight4 + (cutBoxAtSix + 1) * logSecond) ≤ repeatCount * (|B| * log x + (cutBoxAtSix + 1) * (|B| * log x)) :=
    mul_le_mul_of_nonneg_left h5 hFactorNonneg
  nlinarith

end ZetaTheory.GridApproximation.ParameterSelection.LogBudgetBounds
