/- Reading edition
Evaluates trapezoid Mellin transforms at negative integers and bounds difference quotients
to show even and odd series over them are Lipschitz in x with explicit constants.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.T.TrapezoidMellinEvaluations
import P.SpecialSubvarieties.T.TrapezoidMellinSpecialValues
import P.SpecialSubvarieties.T.TrivialPointMellinSumBounds

namespace Deduction2
namespace ExplicitEstimates

open Complex Deduction2.Core

private lemma trapezoidMellin_neg_nat (y : ℝ) (hy : 2 ≤ y) (n : ℕ) (hn : n ≠ 0) :
    trapezoidMellin y (-(n : ℂ) - 1) =
      (((y - 2) - (y - 1) * ((2 : ℝ) ^ n)⁻¹ + (y ^ n)⁻¹) / (((n : ℝ) + 1) * n) : ℝ) := by
  have h0 : -(n : ℂ) - 1 ≠ 0 := by
    have : -(n : ℂ) - 1 = -(((n + 1 : ℕ)) : ℂ) := by push_cast; ring
    rw [this, neg_ne_zero, Nat.cast_ne_zero]
    exact Nat.succ_ne_zero n
  have h1 : -(n : ℂ) - 1 ≠ -1 := by
    intro h
    apply hn
    have : (n : ℂ) = 0 := by linear_combination -h
    exact_mod_cast this
  have e : -(n : ℂ) - 1 + 1 = ((-(n : ℤ) : ℤ) : ℂ) := by push_cast; ring
  rw [trapezoidMellin_eq_closed_form2 y hy _ h0 h1, e, Complex.cpow_intCast, Complex.cpow_intCast, zpow_neg, zpow_neg,
    zpow_natCast, zpow_natCast]
  push_cast
  ring

private lemma inv_pow_shift_bounds (u h : ℝ) (hu : 2 ≤ u) (hh : 0 < h) (n : ℕ) :
    ((u + h) ^ n)⁻¹ ≤ (u ^ n)⁻¹ ∧ (u ^ n)⁻¹ - ((u + h) ^ n)⁻¹ ≤ h := by
  have hu0 : 0 < u := by linarith
  have hUAddHPos : 0 < u + h := by linarith
  have hP : 0 < u ^ n := pow_pos hu0 n
  have hQ : 0 < (u + h) ^ n := pow_pos hUAddHPos n
  refine ⟨inv_anti₀ hP (pow_le_pow_left₀ hu0.le (by linarith) n), ?_⟩
  have ht : (-2 : ℝ) ≤ -h / (u + h) := by
    have : h / (u + h) ≤ 1 := (div_le_one hUAddHPos).mpr (by linarith)
    rw [neg_div]; linarith
  have hb := one_add_mul_le_pow ht n
  have e : 1 + -h / (u + h) = u / (u + h) := by field_simp; ring
  rw [e, div_pow, le_div_iff₀ hQ] at hb
  have hNLeUPow : (n : ℝ) ≤ u ^ n := by
    have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    exact h2.trans (pow_le_pow_left₀ (by norm_num) hu n)
  rw [inv_sub_inv hP.ne' hQ.ne', div_le_iff₀ (mul_pos hP hQ)]
  have key : (n : ℝ) * h * (u + h) ^ n / (u + h) ≤ h * (u ^ n * (u + h) ^ n) := by
    rw [div_le_iff₀ hUAddHPos]
    have h3 := mul_le_mul_of_nonneg_right hNLeUPow (mul_pos hh hQ).le
    have h4 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ u + h by linarith)
      (mul_pos (mul_pos hh hP) hQ).le
    nlinarith [h3, h4]
  have expand : (1 + (n : ℝ) * (-h / (u + h))) * (u + h) ^ n
      = (u + h) ^ n - (n : ℝ) * h * (u + h) ^ n / (u + h) := by ring
  linarith [hb, key, expand]

private lemma difference_quotient_bound (u h d a p q : ℝ) (hh : 0 < h) (hd : 0 < d) (ha0 : 0 ≤ a)
    (hALeOne2 : a ≤ 1) (hpq : p ≤ q) (hqp : q - p ≤ h) :
    |(((u + h) - 2 - ((u + h) - 1) * a + p) / d - (u - 2 - (u - 1) * a + q) / d) / h| ≤
      1 / d := by
  rw [div_sub_div_same, div_div, abs_div, abs_of_pos (mul_pos hd hh),
    div_le_div_iff₀ (mul_pos hd hh) hd]
  have e1 := mul_nonneg hh.le ha0
  have e2 : h * a ≤ h := mul_le_of_le_one_right hh.le hALeOne2
  have hN : |((u + h) - 2 - ((u + h) - 1) * a + p) - (u - 2 - (u - 1) * a + q)| ≤ h := by
    rw [abs_le]; constructor <;> nlinarith
  nlinarith [abs_nonneg (((u + h) - 2 - ((u + h) - 1) * a + p) - (u - 2 - (u - 1) * a + q))]

private lemma trapezoidMellin_diff_quotient_bound (u h : ℝ) (hu : 2 ≤ u) (hh : 0 < h) (n : ℕ)
    (hn : n ≠ 0) :
    ‖(trapezoidMellin (u + h) (-(n : ℂ) - 1) - trapezoidMellin u (-(n : ℂ) - 1)) / h‖ ≤
      1 / (((n : ℝ) + 1) * n) := by
  rw [trapezoidMellin_neg_nat (u + h) (by linarith) n hn, trapezoidMellin_neg_nat u hu n hn,
    ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  obtain ⟨h1, h2⟩ := inv_pow_shift_bounds u h hu hh n
  exact difference_quotient_bound u h _ _ _ _ hh (mul_pos (by positivity) hn') (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) h1 h2

private lemma summable_even_trapezoidMellin (y : ℝ) (hy : 2 ≤ y) :
    Summable (fun k : ℕ => trapezoidMellin y (-(2 * (k : ℂ)))) := by
  have := (NormBounds.summable_trapezoidMellin_trivialPoints y hy 0 (by norm_num)).of_norm
  simpa using this

private lemma summable_odd_trapezoidMellin (y : ℝ) (hy : 2 ≤ y) :
    Summable (fun k : ℕ => trapezoidMellin y (-(2 * (k : ℂ) + 1))) := by
  have := (NormBounds.summable_trapezoidMellin_trivialPoints y hy 1 le_rfl).of_norm
  simpa using this

private lemma norm_tsum_le_basel (g : ℕ → ℂ) (c a : ℝ) (h0 : ‖g 0‖ ≤ c)
    (hk : ∀ j : ℕ, ‖g (j + 1)‖ ≤ a * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)) :
    ‖∑' k, g k‖ ≤ c + a * (Real.pi ^ 2 / 6) := by
  have hMs : HasSum (fun k : ℕ => (if k = 0 then c else 0) + a * (1 / (k : ℝ) ^ 2))
      (c + a * (Real.pi ^ 2 / 6)) :=
    (hasSum_ite_eq 0 c).add (hasSum_zeta_two.mul_left a)
  have hle : ∀ k : ℕ, ‖g k‖ ≤ (if k = 0 then c else 0) + a * (1 / (k : ℝ) ^ 2) := by
    intro k
    cases k with
    | zero => simpa using h0
    | succ j => simpa only [Nat.add_one_ne_zero, ↓reduceIte, zero_add] using hk j
  have hs : Summable (fun k => ‖g k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hMs.summable
  exact (norm_tsum_le_tsum_norm hs).trans (hasSum_le hle hs.hasSum hMs)

private lemma log_increment_bounds (x h : ℝ) (hx : 2 ≤ x) (hh : 0 < h) :
    x * (Real.log (x + h) - Real.log x) ≤ h ∧
      h ≤ (x + h) * (Real.log (x + h) - Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hxh : 0 < x + h := by linarith
  constructor
  · have hLogDiffLeDiv : Real.log (x + h) - Real.log x ≤ h / x := by
      rw [← Real.log_div hxh.ne' hx0.ne']
      have h5 := Real.log_le_sub_one_of_pos (div_pos hxh hx0)
      have hRatioSubOne : (x + h) / x - 1 = h / x := by field_simp; ring
      linarith
    calc x * (Real.log (x + h) - Real.log x) ≤ x * (h / x) :=
          mul_le_mul_of_nonneg_left hLogDiffLeDiv hx0.le
      _ = h := by field_simp
  · have hL2 : Real.log x - Real.log (x + h) ≤ x / (x + h) - 1 := by
      rw [← Real.log_div hx0.ne' hxh.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hx0 hxh)
    have h7 := mul_le_mul_of_nonneg_left hL2 hxh.le
    have e : (x + h) * (x / (x + h) - 1) = -h := by field_simp; ring
    have e2 : (x + h) * (Real.log (x + h) - Real.log x) =
        -((x + h) * (Real.log x - Real.log (x + h))) := by ring
    linarith

private lemma even_sum_diff_quotient_bound (x h : ℝ) (hx : 2 ≤ x) (hh : 0 < h) :
    ‖(∑' k : ℕ, trapezoidMellin (x + h) (-(2 * (k : ℂ))) - ∑' k : ℕ, trapezoidMellin x (-(2 * (k : ℂ)))) / h‖ ≤
      Real.log (x + h) + 1 := by
  have hu0 : 2 ≤ x + h := by linarith
  rw [← (summable_even_trapezoidMellin (x + h) hu0).tsum_sub (summable_even_trapezoidMellin x hx), ← tsum_div_const]
  refine (norm_tsum_le_basel _ (Real.log (x + h) + 1 - 2 * Real.log 2) (1 / 2) ?_ ?_).trans ?_
  · beta_reduce
    simp only [Nat.cast_zero, mul_zero, neg_zero]
    rw [NormBounds.trapezoidMellin_zero (x + h) hu0, NormBounds.trapezoidMellin_zero x hx, ← Complex.ofReal_sub,
      ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨hA, hB⟩ := log_increment_bounds x h hx hh
    have hLogTwoLe10 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hLogTwoLe : Real.log 2 ≤ Real.log (x + h) := Real.log_le_log (by norm_num) hu0
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have e1 := mul_le_mul_of_nonneg_left hLogTwoLe10 hh.le
    have e2 := mul_le_mul_of_nonneg_left hLogTwoLeOne hh.le
    have hMulHLe := mul_le_mul_of_nonneg_left hLogTwoLe hh.le
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh, abs_le]
    constructor <;> nlinarith
  · intro j
    beta_reduce
    have e : -(2 * (((j + 1 : ℕ) : ℂ))) = -(((2 * j + 1 : ℕ) : ℂ)) - 1 := by push_cast; ring
    rw [e]
    refine (trapezoidMellin_diff_quotient_bound x h hx hh _ (by omega)).trans ?_
    rw [show (1 : ℝ) / 2 * (1 / (((j + 1 : ℕ)) : ℝ) ^ 2) = 1 / (2 * (((j + 1 : ℕ)) : ℝ) ^ 2) by
      ring]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    nlinarith [sq_nonneg (j : ℝ), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · nlinarith [Real.pi_pos, Real.pi_lt_d2, Real.log_two_gt_d9]

private lemma odd_sum_diff_quotient_bound (x h : ℝ) (hx : 2 ≤ x) (hh : 0 < h) :
    ‖(∑' k : ℕ, trapezoidMellin (x + h) (-(2 * (k : ℂ) + 1)) - ∑' k : ℕ, trapezoidMellin x (-(2 * (k : ℂ) + 1))) / h‖ ≤
      3 / 2 := by
  have hu0 : 2 ≤ x + h := by linarith
  rw [← (summable_odd_trapezoidMellin (x + h) hu0).tsum_sub (summable_odd_trapezoidMellin x hx), ← tsum_div_const]
  refine (norm_tsum_le_basel _ (Real.log 2) (1 / 4) ?_ ?_).trans ?_
  · beta_reduce
    simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [NormBounds.trapezoidMellin_neg_one (x + h) hu0, NormBounds.trapezoidMellin_neg_one x hx, ← Complex.ofReal_sub,
      ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨hA, _⟩ := log_increment_bounds x h hx hh
    have hLogXLe : Real.log x ≤ Real.log (x + h) := Real.log_le_log (by linarith) (by linarith)
    have hLogTwoLe10 := Real.log_two_gt_d9
    have e1 := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hLogXLe)
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh, abs_le]
    constructor <;> nlinarith
  · intro j
    beta_reduce
    have e : -(2 * (((j + 1 : ℕ) : ℂ)) + 1) = -(((2 * j + 2 : ℕ) : ℂ)) - 1 := by
      push_cast; ring
    rw [e]
    refine (trapezoidMellin_diff_quotient_bound x h hx hh _ (by omega)).trans ?_
    rw [show (1 : ℝ) / 4 * (1 / (((j + 1 : ℕ)) : ℝ) ^ 2) = 1 / (4 * (((j + 1 : ℕ)) : ℝ) ^ 2) by
      ring]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    nlinarith [sq_nonneg (j : ℝ), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · nlinarith [Real.pi_pos, Real.pi_lt_d2, Real.log_two_lt_d9]

theorem even_trapezoid_sum_lipschitz (x y : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    ‖∑' k : ℕ, Core.trapezoidMellin y (-(2 * (k : ℂ))) - ∑' k : ℕ, Core.trapezoidMellin x (-(2 * (k : ℂ)))‖ ≤
      (y - x) * (Real.log y + 1) := by
  obtain ⟨h, rfl⟩ : ∃ h, y = x + h := ⟨y - x, by ring⟩
  have hhNonneg2 : 0 ≤ h := by linarith
  rcases hhNonneg2.eq_or_lt with h0 | hh
  · subst h0; simp
  · have key := even_sum_diff_quotient_bound x h hx hh
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le, div_le_iff₀ hh] at key
    rw [show x + h - x = h by ring]
    linarith

theorem odd_trapezoid_sum_lipschitz (x y : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    ‖∑' k : ℕ, Core.trapezoidMellin y (-(2 * (k : ℂ) + 1)) - ∑' k : ℕ, Core.trapezoidMellin x (-(2 * (k : ℂ) + 1))‖ ≤
      3 / 2 * (y - x) := by
  obtain ⟨h, rfl⟩ : ∃ h, y = x + h := ⟨y - x, by ring⟩
  have hhNonneg2 : 0 ≤ h := by linarith
  rcases hhNonneg2.eq_or_lt with h0 | hh
  · subst h0; simp
  · have key := odd_sum_diff_quotient_bound x h hx hh
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le, div_le_iff₀ hh] at key
    rw [show x + h - x = h by ring]
    linarith

end ExplicitEstimates
end Deduction2
