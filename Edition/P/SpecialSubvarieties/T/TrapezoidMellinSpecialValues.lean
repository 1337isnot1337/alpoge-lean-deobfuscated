/- Reading edition
Evaluates the Mellin transform of the piecewise linear trapezoid weight at s = 1, 0, −1 by
splitting integrals over [1,2] and [2,x], and bounds the resulting logarithmic
expressions.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.T.TrapezoidWeightClosedFormMellin

namespace Deduction2
namespace Core
namespace NormBounds

open Complex Filter Topology MeasureTheory

private lemma ne_zero_of_mem_uicc_of_one_le (a b t : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (ht : t ∈ Set.uIcc a b) :
    t ≠ 0 := by
  rw [Set.uIcc_of_le hab] at ht
  exact (by linarith [ht.1] : (0 : ℝ) < t).ne'

private lemma continuousOn_inv_of_one_le (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc a b) :=
  continuousOn_id.inv₀ (fun t ht => ne_zero_of_mem_uicc_of_one_le a b t ha hab ht)

private lemma continuousOn_inv_sq_of_one_le (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc a b) :=
  (continuousOn_pow 2).inv₀ (fun t ht => pow_ne_zero 2 (ne_zero_of_mem_uicc_of_one_le a b t ha hab ht))

private lemma trapezoid_mul_inv_low (x t : ℝ) (ht : t ∈ Set.uIcc (1 : ℝ) 2) :
    trapezoidWeight x t * t⁻¹ = (x - 2) * (1 - t⁻¹) := by
  have hNeZero51 := ne_zero_of_mem_uicc_of_one_le 1 2 t le_rfl (by norm_num) ht
  rw [Set.uIcc_of_le (by norm_num)] at ht
  obtain ⟨h1, h2⟩ := ht
  unfold trapezoidWeight
  split_ifs <;> first
    | (exfalso; linarith)
    | (have e : t = 1 := (by linarith); subst e; simp; done)
    | (have e : t = 2 := (by linarith); subst e; ring_nf; done)
    | (have e : t = 2 := (by linarith); subst e; field_simp; ring; done)
    | (field_simp; ring; done)
    | (field_simp; done)
    | (ring; done)

private lemma trapezoid_mul_inv_high (x t : ℝ) (hx : 2 ≤ x) (ht : t ∈ Set.uIcc (2 : ℝ) x) :
    trapezoidWeight x t * t⁻¹ = x * t⁻¹ - 1 := by
  have hNeZero51 := ne_zero_of_mem_uicc_of_one_le 2 x t (by norm_num) hx ht
  rw [Set.uIcc_of_le hx] at ht
  obtain ⟨h1, h2⟩ := ht
  unfold trapezoidWeight
  split_ifs <;> first
    | (exfalso; linarith)
    | (have e : t = 1 := (by linarith); subst e; simp; done)
    | (have e : t = 2 := (by linarith); subst e; ring_nf; done)
    | (have e : t = 2 := (by linarith); subst e; field_simp; ring; done)
    | (field_simp; ring; done)
    | (field_simp; done)
    | (ring; done)

private lemma trapezoid_mul_inv_sq_low (x t : ℝ) (ht : t ∈ Set.uIcc (1 : ℝ) 2) :
    trapezoidWeight x t * (t ^ 2)⁻¹ = (x - 2) * (t⁻¹ + -(t ^ 2)⁻¹) := by
  have hNeZero51 := ne_zero_of_mem_uicc_of_one_le 1 2 t le_rfl (by norm_num) ht
  rw [Set.uIcc_of_le (by norm_num)] at ht
  obtain ⟨h1, h2⟩ := ht
  unfold trapezoidWeight
  split_ifs <;> first
    | (exfalso; linarith)
    | (have e : t = 1 := (by linarith); subst e; simp; done)
    | (have e : t = 2 := (by linarith); subst e; ring_nf; done)
    | (have e : t = 2 := (by linarith); subst e; field_simp; ring; done)
    | (field_simp; ring; done)
    | (field_simp; done)
    | (ring; done)

private lemma trapezoid_mul_inv_sq_high (x t : ℝ) (hx : 2 ≤ x) (ht : t ∈ Set.uIcc (2 : ℝ) x) :
    trapezoidWeight x t * (t ^ 2)⁻¹ = -(x * -(t ^ 2)⁻¹) - t⁻¹ := by
  have hNeZero51 := ne_zero_of_mem_uicc_of_one_le 2 x t (by norm_num) hx ht
  rw [Set.uIcc_of_le hx] at ht
  obtain ⟨h1, h2⟩ := ht
  unfold trapezoidWeight
  split_ifs <;> first
    | (exfalso; linarith)
    | (have e : t = 1 := (by linarith); subst e; simp; done)
    | (have e : t = 2 := (by linarith); subst e; ring_nf; done)
    | (have e : t = 2 := (by linarith); subst e; field_simp; ring; done)
    | (field_simp; ring; done)
    | (field_simp; done)
    | (ring; done)

private lemma integral_trapezoid_mul_inv (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in (1 : ℝ)..x, trapezoidWeight x t * t⁻¹ = x * Real.log x - 2 * (x - 1) * Real.log 2 := by
  have hc : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => trapezoidWeight x t * t⁻¹) volume a b := fun a b ha hab =>
    ((continuous_trapezoidWeight x hx).continuousOn.mul (continuousOn_inv_of_one_le a b ha hab)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 1 2 le_rfl (by norm_num))
    (hc 2 x (by norm_num) hx)]
  rw [intervalIntegral.integral_congr (fun t ht => trapezoid_mul_inv_low x t ht),
    intervalIntegral.integral_congr (fun t ht => trapezoid_mul_inv_high x t hx ht)]
  have d1 : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun t => (x - 2) * (t - Real.log t)) ((x - 2) * (1 - t⁻¹)) t := fun t ht =>
    ((hasDerivAt_id' t).sub (Real.hasDerivAt_log (ne_zero_of_mem_uicc_of_one_le 1 2 t le_rfl (by norm_num) ht))).const_mul
      (x - 2)
  have d2 : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun t => x * Real.log t - t) (x * t⁻¹ - 1) t := fun t ht =>
    ((Real.hasDerivAt_log (ne_zero_of_mem_uicc_of_one_le 2 x t (by norm_num) hx ht)).const_mul x).sub (hasDerivAt_id' t)
  have hIntegrableOneTwo : IntervalIntegrable (fun t : ℝ => (x - 2) * (1 - t⁻¹)) volume 1 2 :=
    (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_inv_of_one_le 1 2 le_rfl (by norm_num)))).intervalIntegrable
  have hIntegrable27 : IntervalIntegrable (fun t : ℝ => x * t⁻¹ - 1) volume 2 x :=
    ((continuousOn_const.mul (continuousOn_inv_of_one_le 2 x (by norm_num) hx)).sub
      continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d1 hIntegrableOneTwo,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d2 hIntegrable27]
  simp only [Real.log_one]
  ring

private lemma integral_trapezoid_mul_inv_sq (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in (1 : ℝ)..x, trapezoidWeight x t * (t ^ 2)⁻¹ = (x - 1) * Real.log 2 - Real.log x := by
  have hx0 : x ≠ 0 := by positivity
  have hc : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => trapezoidWeight x t * (t ^ 2)⁻¹) volume a b := fun a b ha hab =>
    ((continuous_trapezoidWeight x hx).continuousOn.mul (continuousOn_inv_sq_of_one_le a b ha hab)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 1 2 le_rfl (by norm_num))
    (hc 2 x (by norm_num) hx)]
  rw [intervalIntegral.integral_congr (fun t ht => trapezoid_mul_inv_sq_low x t ht),
    intervalIntegral.integral_congr (fun t ht => trapezoid_mul_inv_sq_high x t hx ht)]
  have d1 : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun t => (x - 2) * (Real.log t + t⁻¹)) ((x - 2) * (t⁻¹ + -(t ^ 2)⁻¹)) t :=
    fun t ht => by
      have h0 := ne_zero_of_mem_uicc_of_one_le 1 2 t le_rfl (by norm_num) ht
      exact ((Real.hasDerivAt_log h0).add (hasDerivAt_inv h0)).const_mul (x - 2)
  have d2 : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun t => -(x * t⁻¹) - Real.log t) (-(x * -(t ^ 2)⁻¹) - t⁻¹) t :=
    fun t ht => by
      have h0 := ne_zero_of_mem_uicc_of_one_le 2 x t (by norm_num) hx ht
      exact (((hasDerivAt_inv h0).const_mul x).neg).sub (Real.hasDerivAt_log h0)
  have hIntegrableOneTwo : IntervalIntegrable (fun t : ℝ => (x - 2) * (t⁻¹ + -(t ^ 2)⁻¹)) volume 1 2 :=
    (continuousOn_const.mul ((continuousOn_inv_of_one_le 1 2 le_rfl (by norm_num)).add
      (continuousOn_inv_sq_of_one_le 1 2 le_rfl (by norm_num)).neg)).intervalIntegrable
  have hIntegrable27 : IntervalIntegrable (fun t : ℝ => -(x * -(t ^ 2)⁻¹) - t⁻¹) volume 2 x :=
    ((continuousOn_const.mul (continuousOn_inv_sq_of_one_le 2 x (by norm_num) hx).neg).neg.sub
      (continuousOn_inv_of_one_le 2 x (by norm_num) hx)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d1 hIntegrableOneTwo,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d2 hIntegrable27]
  simp only [Real.log_one]
  rw [mul_inv_cancel₀ hx0]
  ring

theorem trapezoidMellin_one (x : ℝ) (hx : 2 ≤ x) : trapezoidMellin x 1 = ((x - 1) * (x - 2) / 2 : ℝ) := by
  rw [trapezoidMellin_eq_closed_form x hx 1 one_ne_zero (by norm_num)]
  have e : (1 : ℂ) + 1 = 2 := by norm_num
  rw [e]
  simp only [Complex.cpow_two]
  push_cast
  ring

theorem trapezoidMellin_zero (x : ℝ) (hx : 2 ≤ x) :
    trapezoidMellin x 0 = (x * Real.log x - 2 * (x - 1) * Real.log 2 : ℝ) := by
  have key : Set.EqOn (fun t : ℝ => ((trapezoidWeight x t : ℝ) : ℂ) * (t : ℂ) ^ ((0 : ℂ) - 1))
      (fun t => ((trapezoidWeight x t * t⁻¹ : ℝ) : ℂ)) (Set.uIcc 1 x) := by
    intro t _
    simp only [zero_sub, Complex.cpow_neg_one, Complex.ofReal_mul, Complex.ofReal_inv]
  unfold trapezoidMellin
  rw [intervalIntegral.integral_congr key, intervalIntegral.integral_ofReal, integral_trapezoid_mul_inv x hx]

theorem trapezoidMellin_neg_one (x : ℝ) (hx : 2 ≤ x) :
    trapezoidMellin x (-1) = ((x - 1) * Real.log 2 - Real.log x : ℝ) := by
  have key : Set.EqOn (fun t : ℝ => ((trapezoidWeight x t : ℝ) : ℂ) * (t : ℂ) ^ ((-1 : ℂ) - 1))
      (fun t => ((trapezoidWeight x t * (t ^ 2)⁻¹ : ℝ) : ℂ)) (Set.uIcc 1 x) := by
    intro t _
    have e : (-1 : ℂ) - 1 = -2 := by norm_num
    simp only [e, Complex.cpow_neg, Complex.cpow_two, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow]
  unfold trapezoidMellin
  rw [intervalIntegral.integral_congr key, intervalIntegral.integral_ofReal, integral_trapezoid_mul_inv_sq x hx]

theorem trapezoidMellin_values_bounds (x : ℝ) (hx : 2 ≤ x) :
    0 ≤ x * Real.log x - 2 * (x - 1) * Real.log 2 ∧
      x * Real.log x - 2 * (x - 1) * Real.log 2 ≤ x * Real.log x ∧
      0 ≤ (x - 1) * Real.log 2 - Real.log x ∧ (x - 1) * Real.log 2 - Real.log x ≤ x := by
  have hHalfLtLogTwo : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  have hLogTwoLtOne : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hx0 : 0 < x := by linarith
  have hLogXNonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have h1 : Real.log (2 / x) ≤ 2 / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by norm_num) hx0.ne'] at h1
  have hm := mul_le_mul_of_nonneg_left h1 hx0.le
  have e : x * (2 / x) = 2 := by field_simp
  have hLogBound : x * Real.log 2 - x * Real.log x ≤ 2 - x := by
    have : x * (Real.log 2 - Real.log x) ≤ x * (2 / x) - x := by linarith [hm]
    linarith
  have h3 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hx0.ne' (by norm_num)] at h3
  have p1 := mul_nonneg (sub_nonneg.2 hx) (by linarith : (0 : ℝ) ≤ 1 - Real.log 2)
  have p2 := mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1) (by linarith : (0 : ℝ) ≤ Real.log 2)
  have hNonneg := mul_nonneg (sub_nonneg.2 hx) (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)
  have hNonnegAux := mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1) (by linarith : (0 : ℝ) ≤ 1 - Real.log 2)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

end NormBounds
end Core
end Deduction2
