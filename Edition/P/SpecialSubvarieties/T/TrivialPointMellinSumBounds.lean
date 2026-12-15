/- Reading edition
Uses a telescoping series to bound trapezoid Mellin transforms at negative even and odd
integers, giving summability and explicit bounds x log x + 2x and 2x for the two sums.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.T.TrapezoidWeightClosedFormMellin
import P.SpecialSubvarieties.T.TrapezoidMellinSpecialValues

namespace Deduction2
namespace Core
namespace NormBounds

open Complex Filter Topology MeasureTheory

private lemma sum_telescoping_reciprocal_product (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp
    ring

private lemma sum_reciprocal_product_le_one (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 1 := by
  rw [sum_telescoping_reciprocal_product]
  have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

private lemma summable_tsum_reciprocal_product_le (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun k : ℕ => x / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ∧
      ∑' k : ℕ, x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ x := by
  have hnn : ∀ k : ℕ, 0 ≤ x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := fun k => by positivity
  have hTelescopeLe : ∀ n : ℕ, ∑ k ∈ Finset.range n, x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ x := by
    intro n
    have h := sum_reciprocal_product_le_one n
    have : ∑ k ∈ Finset.range n, x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
        x * ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this]
    nlinarith
  exact ⟨summable_of_sum_range_le hnn hTelescopeLe, Real.tsum_le_of_sum_range_le hnn hTelescopeLe⟩

private lemma norm_trapezoidMellin_trivialPoint_le (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) (k : ℕ) :
    ‖trapezoidMellin x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖ ≤ x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  set t : ℝ := 2 * ((k : ℝ) + 1) + r with htDef
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ht : 2 ≤ t := by rw [htDef]; linarith
  have hs : (-(2 * (((k + 1 : ℕ)) : ℂ) + r)) = -((t : ℝ) : ℂ) := by
    rw [htDef]; push_cast; ring
  rw [hs]
  have h0 : -((t : ℝ) : ℂ) ≠ 0 := by
    rw [neg_ne_zero, Complex.ofReal_ne_zero]; linarith
  have h1 : -((t : ℝ) : ℂ) ≠ -1 := by
    intro h
    have h' : ((t : ℝ) : ℂ) = 1 := neg_inj.mp h
    rw [Complex.ofReal_eq_one] at h'
    linarith
  rw [trapezoidMellin_eq_closed_form x hx _ h0 h1]
  have he : -((t : ℝ) : ℂ) + 1 = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  have hCpowCast : (2 : ℂ) ^ (((1 - t : ℝ)) : ℂ) = (((2 : ℝ) ^ (1 - t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hxc : (x : ℂ) ^ (((1 - t : ℝ)) : ℂ) = ((x ^ (1 - t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ x)]
  rw [he, hCpowCast, hxc]
  set a : ℝ := (2 : ℝ) ^ (1 - t) with haDef
  set b : ℝ := x ^ (1 - t) with hbDef2
  have hQuotEq : (((x : ℂ) - 2) - ((x : ℂ) - 1) * (a : ℂ) + (b : ℂ)) / (-((t : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ))
      = ((((x - 2) - (x - 1) * a + b) / (t * (t - 1)) : ℝ) : ℂ) := by
    push_cast
    have htc : ((t : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; linarith
    have hTSubOneNe : ((t : ℝ) : ℂ) - 1 ≠ 0 := by
      intro h
      have : ((t : ℝ) : ℂ) = 1 := by linear_combination h
      rw [Complex.ofReal_eq_one] at this
      linarith
    have hOneSubNe2 : (1 : ℂ) - ((t : ℝ) : ℂ) ≠ 0 := by
      intro h; exact hTSubOneNe (by linear_combination -h)
    field_simp
    ring
  rw [hQuotEq, Complex.norm_real, Real.norm_eq_abs]
  have ha0 : 0 ≤ a := by rw [haDef]; positivity
  have hBNonneg : 0 ≤ b := by rw [hbDef2]; exact Real.rpow_nonneg (by linarith) _
  have hALeOne : a ≤ 1 := by
    rw [haDef]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hb1 : b ≤ 1 := by
    rw [hbDef2]; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hD : 0 < t * (t - 1) := by nlinarith
  have hE : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have hProdLe : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ t * (t - 1) := by rw [htDef]; nlinarith
  have hN : |(x - 2) - (x - 1) * a + b| ≤ x := by
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_div, abs_of_pos hD]
  exact div_le_div₀ (by linarith) hN hE hProdLe

private lemma summable_tsum_trivialPoints_le (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Summable (fun k : ℕ => ‖trapezoidMellin x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖) ∧
      ∑' k : ℕ, ‖trapezoidMellin x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖ ≤ x := by
  obtain ⟨hs, hle⟩ := summable_tsum_reciprocal_product_le x (by linarith)
  have hs' : Summable (fun k : ℕ => ‖trapezoidMellin x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (norm_trapezoidMellin_trivialPoint_le x hx r hr) hs
  refine ⟨hs', le_trans ?_ hle⟩
  exact Summable.tsum_le_tsum (norm_trapezoidMellin_trivialPoint_le x hx r hr) hs' hs

theorem summable_trapezoidMellin_trivialPoints (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Summable (fun k : ℕ => ‖trapezoidMellin x (-(2 * (k : ℂ) + r))‖) := by
  have h := (summable_tsum_trivialPoints_le x hx r hr).1
  exact (summable_nat_add_iff 1).mp h

theorem norm_tsum_even_trivialPoints_le (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, trapezoidMellin x (-(2 * (k : ℂ)))‖ ≤ x * Real.log x + 2 * x := by
  have hInst5 := summable_tsum_trivialPoints_le x hx 0 (by norm_num)
  simp only [Nat.cast_zero, add_zero] at hInst5
  have hS : Summable (fun k : ℕ => trapezoidMellin x (-(2 * (k : ℂ)))) := by
    have h := summable_trapezoidMellin_trivialPoints x hx 0 (by norm_num)
    simp only [Nat.cast_zero, add_zero] at h
    exact h.of_norm
  rw [hS.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, neg_zero]
  have h0 : ‖trapezoidMellin x 0‖ ≤ x * Real.log x := by
    rw [trapezoidMellin_zero x hx, Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨a, b, _, _⟩ := trapezoidMellin_values_bounds x hx
    constructor <;> nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
  have h1 : ‖∑' k : ℕ, trapezoidMellin x (-(2 * (((k + 1 : ℕ)) : ℂ)))‖ ≤ x :=
    (norm_tsum_le_tsum_norm hInst5.1).trans hInst5.2
  refine (norm_add_le _ _).trans ((add_le_add h0 h1).trans ?_)
  linarith

theorem norm_tsum_odd_trivialPoints_le (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, trapezoidMellin x (-(2 * (k : ℂ) + 1))‖ ≤ 2 * x := by
  have hInst5 := summable_tsum_trivialPoints_le x hx 1 le_rfl
  simp only [Nat.cast_one] at hInst5
  have hS : Summable (fun k : ℕ => trapezoidMellin x (-(2 * (k : ℂ) + 1))) := by
    have h := summable_trapezoidMellin_trivialPoints x hx 1 le_rfl
    simp only [Nat.cast_one] at h
    exact h.of_norm
  rw [hS.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have h0 : ‖trapezoidMellin x (-1)‖ ≤ x := by
    rw [trapezoidMellin_neg_one x hx, Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨_, _, a, b⟩ := trapezoidMellin_values_bounds x hx
    constructor <;> linarith
  have h1 : ‖∑' k : ℕ, trapezoidMellin x (-(2 * (((k + 1 : ℕ)) : ℂ) + 1))‖ ≤ x :=
    (norm_tsum_le_tsum_norm hInst5.1).trans hInst5.2
  refine (norm_add_le _ _).trans ((add_le_add h0 h1).trans ?_)
  linarith

end NormBounds
end Core
end Deduction2
