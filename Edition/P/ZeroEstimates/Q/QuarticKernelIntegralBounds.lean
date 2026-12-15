/- Reading edition
Computes piecewise formulas for the quartic kernel and its integral, proves uniform bounds
and controls variation of the normalized integral by logarithmic distance.
-/

module
public import P.ZeroEstimates.Q.QuarticKernelPrimeSumGaps

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Set

private theorem quartic_kernel_eq_cubic {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    quarticKernel y = 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : max (1 - y) 0 = 1 - y := max_eq_left (by linarith)
  rw [quarticKernel, h, div_eq_iff hy.ne']
  ring

private theorem quartic_kernel_eq_reciprocal {y : ℝ} (hy : 1 ≤ y) : quarticKernel y = 1 / y := by
  have h : max (1 - y) 0 = 0 := max_eq_right (by linarith)
  rw [quarticKernel, h]
  norm_num

theorem one_le_quartic_kernel_cubic {y : ℝ} (hy1 : y ≤ 1) : 1 ≤ 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : 0 ≤ (1 - y) * (3 - 3 * y + y ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (y - 3 / 2)])
  nlinarith [h]

theorem quartic_kernel_nonneg_of_pos {y : ℝ} (hy : 0 < y) : 0 ≤ quarticKernel y := by
  rcases le_total y 1 with h | h
  · rw [quartic_kernel_eq_cubic hy h]
    linarith [one_le_quartic_kernel_cubic h]
  · rw [quartic_kernel_eq_reciprocal h]
    positivity

theorem quartic_kernel_le_four_of_pos {y : ℝ} (hy : 0 < y) : quarticKernel y ≤ 4 := by
  rcases le_total y 1 with h | h
  · rw [quartic_kernel_eq_cubic hy h]
    have : 0 ≤ y * (6 - 4 * y + y ^ 2) := mul_nonneg hy.le (by nlinarith [sq_nonneg (y - 2)])
    nlinarith [this]
  · rw [quartic_kernel_eq_reciprocal h, div_le_iff₀ (by linarith)]
    linarith

theorem linear_lower_bound_quartic_kernel {y : ℝ} (hy : 0 < y) : 4 - 6 * y ≤ quarticKernel y := by
  rcases le_total y 1 with h | h
  · rw [quartic_kernel_eq_cubic hy h]
    nlinarith [mul_nonneg (sq_nonneg y) (by linarith : (0 : ℝ) ≤ 4 - y)]
  · rw [quartic_kernel_eq_reciprocal h]
    have : (0 : ℝ) ≤ 1 / y := by positivity
    linarith

theorem quartic_kernel_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ quarticKernel y := by
  rcases hy.lt_or_eq with h | h
  · exact quartic_kernel_nonneg_of_pos h
  · subst h
    simp [quarticKernel]

theorem quartic_kernel_le_four {y : ℝ} (hy : 0 ≤ y) : quarticKernel y ≤ 4 := by
  rcases hy.lt_or_eq with h | h
  · exact quartic_kernel_le_four_of_pos h
  · subst h
    simp [quarticKernel]

theorem measurable_quartic_kernel : Measurable quarticKernel := by
  show Measurable fun y : ℝ => (1 - (max (1 - y) 0) ^ 4) / y
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

theorem interval_integrable_quartic_kernel2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable quarticKernel volume a b := by
  refine (intervalIntegrable_const (c := (4 : ℝ))).mono_fun' measurable_quartic_kernel.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx => ?_
  have hx0 : 0 ≤ x := le_trans (le_min ha hb) hx.1.le
  show ‖quarticKernel x‖ ≤ 4
  rw [Real.norm_eq_abs, abs_of_nonneg (quartic_kernel_nonneg hx0)]
  exact quartic_kernel_le_four hx0

private theorem quartic_integral_eq_polynomial {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    quarticKernelIntegral y = 4 * y - 3 * y ^ 2 + 4 / 3 * y ^ 3 - y ^ 4 / 4 := by
  have hc : ∫ u in (0 : ℝ)..y, quarticKernel u = ∫ u in (0 : ℝ)..y, (4 - 6 * u + 4 * u ^ 2 - u ^ 3) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le hy] at hu
    exact quartic_kernel_eq_cubic hu.1 (hu.2.trans hy1)
  rw [quarticKernelIntegral, hc]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) y, HasDerivAt (fun v : ℝ => 4 * v - 3 * v ^ 2 + 4 / 3 * v ^ 3 - v ^ 4 / 4)
      (4 - 6 * u + 4 * u ^ 2 - u ^ 3) u := by
    intro u _
    have h := ((((hasDerivAt_id u).const_mul 4).sub ((hasDerivAt_pow 2 u).const_mul 3)).add
      ((hasDerivAt_pow 3 u).const_mul (4 / 3))).sub ((hasDerivAt_pow 4 u).div_const 4)
    exact h.congr_deriv (by norm_num <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

private theorem quartic_integral_eq_const_add_log {y : ℝ} (hy : 1 ≤ y) :
    quarticKernelIntegral y = 25 / 12 + log y := by
  have hZeroOne := interval_integrable_quartic_kernel2 (le_refl (0 : ℝ)) zero_le_one
  have hOneY := interval_integrable_quartic_kernel2 zero_le_one (by linarith : (0 : ℝ) ≤ y)
  rw [quarticKernelIntegral, ← intervalIntegral.integral_add_adjacent_intervals hZeroOne hOneY]
  have e1 : ∫ u in (0 : ℝ)..1, quarticKernel u = 25 / 12 := by
    have h := quartic_integral_eq_polynomial (y := 1) zero_le_one le_rfl
    rw [quarticKernelIntegral] at h
    rw [h]
    norm_num
  have hEqOnReciprocal : Set.EqOn quarticKernel (fun u => 1 / u) (Set.uIcc 1 y) := fun u hu => by
    rw [Set.uIcc_of_le hy] at hu
    exact quartic_kernel_eq_reciprocal hu.1
  rw [e1, intervalIntegral.integral_congr hEqOnReciprocal, integral_one_div_of_pos zero_lt_one (by linarith), div_one]

theorem quartic_kernel_integral_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ quarticKernelIntegral y :=
  intervalIntegral.integral_nonneg hy fun u hu => quartic_kernel_nonneg hu.1

theorem quartic_integral_le_four_mul {y : ℝ} (hy : 0 ≤ y) : quarticKernelIntegral y ≤ 4 * y := by
  have h := intervalIntegral.integral_mono_on hy (interval_integrable_quartic_kernel2 le_rfl hy)
    (intervalIntegrable_const (c := (4 : ℝ))) fun u hu => quartic_kernel_le_four hu.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  rw [quarticKernelIntegral]
  linarith

theorem quartic_integral_le_four_add_log_pos {y : ℝ} (hy : 0 < y) : quarticKernelIntegral y ≤ 4 + max (log y) 0 := by
  rcases le_total y 1 with h | h
  · rw [quartic_integral_eq_polynomial hy.le h]
    have : 0 ≤ y ^ 2 * (3 - 4 / 3 * y + y ^ 2 / 4) := mul_nonneg (sq_nonneg y) (by nlinarith)
    nlinarith [le_max_right (log y) 0, this]
  · rw [quartic_integral_eq_const_add_log h]
    linarith [le_max_left (log y) 0]

theorem hasDerivAt_quartic_kernel_integral {y : ℝ} (hy : 0 < y) :
    HasDerivAt quarticKernelIntegral (quarticKernel y) y := by
  have hc : ContinuousAt quarticKernel y := by
    show ContinuousAt (fun y : ℝ => (1 - (max (1 - y) 0) ^ 4) / y) y
    exact ((continuous_const.sub (((continuous_const.sub continuous_id).max continuous_const).pow 4))).continuousAt.div
      continuousAt_id hy.ne'
  exact intervalIntegral.integral_hasDerivAt_right (interval_integrable_quartic_kernel2 le_rfl hy.le)
    measurable_quartic_kernel.aestronglyMeasurable.stronglyMeasurableAtFilter hc

theorem quartic_average_log_variation_le {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) :
    |quarticKernelIntegral y₁ / y₁ - quarticKernelIntegral y₀ / y₀| ≤ 8 * |log (y₁ / y₀)| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => quarticKernelIntegral (exp s) * exp (-s))
      (quarticKernel (exp t) - quarticKernelIntegral (exp t) * exp (-t)) t := by
    intro t
    have h1 := (hasDerivAt_quartic_kernel_integral (exp_pos t)).comp t (hasDerivAt_exp t)
    have h2 := (hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have d : quarticKernel (exp t) * exp t * exp (-t) + quarticKernelIntegral (exp t) * (exp (-t) * -1) =
        quarticKernel (exp t) - quarticKernelIntegral (exp t) * exp (-t) := by
      linear_combination quarticKernel (exp t) * e
    exact (h1.mul h2).congr_deriv d
  have hb : ∀ t : ℝ, ‖quarticKernel (exp t) - quarticKernelIntegral (exp t) * exp (-t)‖ ≤ 4 := by
    intro t
    have hExpEstimate := quartic_kernel_nonneg_of_pos (exp_pos t)
    have hExpEstimateAux := quartic_kernel_le_four_of_pos (exp_pos t)
    have hExpProductNonneg : 0 ≤ quarticKernelIntegral (exp t) * exp (-t) :=
      mul_nonneg (quartic_kernel_integral_nonneg (exp_pos t).le) (exp_pos _).le
    have hExpProductLeFour : quarticKernelIntegral (exp t) * exp (-t) ≤ 4 := by
      have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
      calc quarticKernelIntegral (exp t) * exp (-t) ≤ 4 * exp t * exp (-t) :=
            mul_le_mul_of_nonneg_right (quartic_integral_le_four_mul (exp_pos t).le) (exp_pos _).le
        _ = 4 := by rw [mul_assoc, e, mul_one]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have key := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) (Set.mem_univ (log y₀)) (Set.mem_univ (log y₁))
  simp only [exp_neg, exp_log hy₀, exp_log hy₁, Real.norm_eq_abs] at key
  rw [log_div hy₁.ne' hy₀.ne', div_eq_mul_inv, div_eq_mul_inv]
  linarith [abs_nonneg (log y₁ - log y₀)]

end ZeroEstimates
