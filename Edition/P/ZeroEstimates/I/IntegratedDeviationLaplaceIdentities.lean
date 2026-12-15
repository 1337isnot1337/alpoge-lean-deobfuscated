/- Reading edition
Computes the Laplace transforms on Re(s) > 0 of the normalized log-weighted prime sum
minus a constant α and of the integrated deviation, relating the two transforms by a
factor of 1/s.
-/

module

public import P.ZeroEstimates.W.WeightedPrimeSumLaplaceTransform

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

variable {a : ℕ → ℝ} {α : ℝ}

theorem laplace_weightedPrimeSum_sub_const (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) {s : ℂ}
    (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), ((logWeightedPrimeSum a (exp t) * exp (-t) - α : ℝ) : ℂ) *
        Complex.exp (-s * t) =
      (∫ t in Set.Ioi (0 : ℝ), (logWeightedPrimeSum a (exp t) : ℂ) *
        Complex.exp (-(s + 1) * t)) - α / s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hExpProductEq : ∀ t : ℝ, ((logWeightedPrimeSum a (exp t) * exp (-t) - α : ℝ) : ℂ) *
      Complex.exp (-s * t) = (logWeightedPrimeSum a (exp t) : ℂ) *
        Complex.exp (-(s + 1) * t) - α * Complex.exp (-s * t) := by
    intro t
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [show -(s + 1) * (t : ℂ) = -(t : ℂ) + -s * t by ring, Complex.exp_add]
    ring
  have hE : IntegrableOn (fun t : ℝ => Complex.exp (-s * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using hs) 0
  have hP : IntegrableOn (fun t : ℝ => (logWeightedPrimeSum a (exp t) : ℂ) *
      Complex.exp (-(s + 1) * t)) (Set.Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => log 4 * rexp (-(s.re * t))) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 hs).const_mul (log 4))
        (fun t _ => by simp only [neg_mul]) measurableSet_Ioi
    refine Integrable.mono' hb ((Complex.continuous_ofReal.comp
      (continuous_log_weighted_prime_sum_exp a)).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [norm_mul, norm_exp_neg_mul_real, Complex.norm_real,
      Real.norm_of_nonneg (log_weighted_prime_sum_exp_nonneg ha t)]
    have hReAddOne : (s + 1).re = s.re + 1 := by simp
    rw [hReAddOne]
    calc logWeightedPrimeSum a (exp t) * rexp (-((s.re + 1) * t))
        ≤ log 4 * exp t * rexp (-((s.re + 1) * t)) :=
          mul_le_mul_of_nonneg_right ((log_weighted_prime_sum_exp_le_one ha' t).trans
            (prime_log_sum_exp_le_log_four_mul_exp t)) (exp_pos _).le
      _ = log 4 * rexp (-(s.re * t)) := by
          rw [mul_assoc, ← exp_add]
          congr 2
          ring
  simp_rw [hExpProductEq]
  rw [integral_sub hP (hE.const_mul _), integral_const_mul,
    integral_exp_mul_complex_Ioi (by simpa using hs) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

theorem laplace_integratedDeviation2 (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (integratedDeviation a α t : ℂ) * Complex.exp (-s * t) =
      1 / s * ∫ t in Set.Ioi (0 : ℝ),
        ((logWeightedPrimeSum a (exp t) * exp (-t) - α : ℝ) : ℂ) * Complex.exp (-s * t) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hu : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => (integratedDeviation a α t : ℂ))
      (((logWeightedPrimeSum a (exp x) * exp (-x) - α : ℝ) : ℂ)) x :=
    fun x _ => (has_deriv_at_integrated_deviation a α x).ofReal_comp
  have hExpAntideriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -Complex.exp (-s * t) / s)
      (Complex.exp (-s * x)) x := by
    intro x _
    have h := (((hasDerivAt_id (x : ℂ)).const_mul (-s)).cexp.neg).div_const s
    have h' := h.comp_ofReal
    convert h' using 1
    · funext y
      simp only [Pi.neg_apply, id]
    · simp only [id]
      field_simp
  have hContinuousCast : Continuous fun t : ℝ => (integratedDeviation a α t : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_integrated_deviation a α)
  have hContinuousExp : Continuous fun t : ℝ => Complex.exp (-s * t) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have huv : IntegrableOn ((fun t : ℝ => (integratedDeviation a α t : ℂ)) *
      fun t : ℝ => Complex.exp (-s * t)) (Set.Ioi 0) := by
    refine Integrable.mono' ((integrable_on_mul_exp_neg_mul hs).const_mul (2 + |α|))
      (hContinuousCast.mul hContinuousExp).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [Pi.mul_apply, norm_mul, norm_exp_neg_mul_real, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_integrated_deviation_le ha ha' α t
    rw [abs_of_pos ht'] at h1
    calc |integratedDeviation a α t| * rexp (-(s.re * t)) ≤ (2 + |α|) * t * rexp (-(s.re * t)) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = (2 + |α|) * (t * rexp (-(s.re * t))) := by ring
  have hu'v : IntegrableOn ((fun t : ℝ => ((logWeightedPrimeSum a (exp t) * exp (-t) - α : ℝ) :
      ℂ)) * fun t : ℝ => -Complex.exp (-s * t) / s) (Set.Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => (2 + |α|) * (rexp (-(s.re * t)) / ‖s‖)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (((exp_neg_integrableOn_Ioi 0 hs).div_const ‖s‖).const_mul (2 + |α|))
        (fun t _ => by simp only [neg_mul]) measurableSet_Ioi
    refine Integrable.mono' hb
      (((Complex.continuous_ofReal.comp (continuous_norm_prime_sum_sub a α)).mul
        (hContinuousExp.neg.div_const s))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Pi.mul_apply, norm_mul, norm_div, norm_neg, norm_exp_neg_mul_real, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_norm_prime_sum_sub_le_two_add_abs ha ha' α t)
      (div_nonneg (exp_pos _).le hsn.le)
  have h0 : Tendsto ((fun t : ℝ => (integratedDeviation a α t : ℂ)) *
      fun t : ℝ => -Complex.exp (-s * t) / s) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous ((fun t : ℝ => (integratedDeviation a α t : ℂ)) *
        fun t : ℝ => -Complex.exp (-s * t) / s) := hContinuousCast.mul (hContinuousExp.neg.div_const s)
    have h := hc.tendsto 0
    simp only [Pi.mul_apply, integratedDeviation, intervalIntegral.integral_same,
      Complex.ofReal_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto ((fun t : ℝ => (integratedDeviation a α t : ℂ)) *
      fun t : ℝ => -Complex.exp (-s * t) / s) atTop (𝓝 0) := by
    have ha0 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s.re hs).div_const ‖s‖).const_mul (2 + |α|)
    rw [zero_div, mul_zero] at ha0
    refine squeeze_zero_norm' ?_ ha0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Pi.mul_apply, norm_mul, norm_div, norm_neg, norm_exp_neg_mul_real, Complex.norm_real,
      Real.norm_eq_abs, rpow_one, neg_mul]
    have h1 := abs_integrated_deviation_le ha ha' α t
    rw [abs_of_nonneg ht] at h1
    calc |integratedDeviation a α t| * (rexp (-(s.re * t)) / ‖s‖)
        ≤ (2 + |α|) * t * (rexp (-(s.re * t)) / ‖s‖) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (exp_pos _).le hsn.le)
      _ = (2 + |α|) * (t * rexp (-(s.re * t)) / ‖s‖) := by ring
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hExpAntideriv huv hu'v h0 hinf
  rw [h]
  have hExpProductEq2 : ∀ t : ℝ, ((logWeightedPrimeSum a (exp t) * exp (-t) - α : ℝ) : ℂ) *
      (-Complex.exp (-s * t) / s) =
      -(1 / s) * (((logWeightedPrimeSum a (exp t) * exp (-t) - α : ℝ) : ℂ) *
        Complex.exp (-s * t)) :=
    fun t => by ring
  simp_rw [hExpProductEq2]
  rw [integral_const_mul]
  ring

end ZeroEstimates
