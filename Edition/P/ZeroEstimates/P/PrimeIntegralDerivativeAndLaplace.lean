/- Reading edition
Establishes the derivative, continuity, linear growth bound, and Laplace transform
integration-by-parts identities for the antiderivative of a normalized prime logarithmic
sum.
-/

module

public import P.ZeroEstimates.L.LogarithmicPrimeSumCalculus
public import P.ZeroEstimates.S.ShiftedRampLaplaceTransforms

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

theorem hasDerivAt_primeIntegral (t : ℝ) :
    HasDerivAt logPrimeErrorPrimitive (logWeightedPrimeSum2 (exp t) * exp (-t) - 1) t :=
  (continuous_normalized_prime_error.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem continuous_primeIntegral : Continuous logPrimeErrorPrimitive :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_primeIntegral t).continuousAt

theorem abs_primeIntegral_le_abs (t : ℝ) : |logPrimeErrorPrimitive t| ≤ |t| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1)
    (f := fun u : ℝ => logWeightedPrimeSum2 (exp u) * exp (-u) - 1)
    fun u _ => by rw [Real.norm_eq_abs]; exact abs_normalized_prime_error_le_one u
  simpa [logPrimeErrorPrimitive, Real.norm_eq_abs] using h

theorem laplace_primeIntegral_eq_div_mul {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (logPrimeErrorPrimitive t : ℂ) * Complex.exp (-s * t) =
      1 / s * ∫ t in Set.Ioi (0 : ℝ),
        ((logWeightedPrimeSum2 (exp t) * exp (-t) - 1 : ℝ) : ℂ) * Complex.exp (-s * t) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hu : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => (logPrimeErrorPrimitive t : ℂ))
      (((logWeightedPrimeSum2 (exp x) * exp (-x) - 1 : ℝ) : ℂ)) x :=
    fun x _ => (hasDerivAt_primeIntegral x).ofReal_comp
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
  have hContinuousCast : Continuous fun t : ℝ => (logPrimeErrorPrimitive t : ℂ) :=
    Complex.continuous_ofReal.comp continuous_primeIntegral
  have hContinuousExp : Continuous fun t : ℝ => Complex.exp (-s * t) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have huv : IntegrableOn ((fun t : ℝ => (logPrimeErrorPrimitive t : ℂ)) *
      fun t : ℝ => Complex.exp (-s * t)) (Set.Ioi 0) := by
    refine Integrable.mono' (integrable_on_mul_exp_neg_mul hs) (hContinuousCast.mul hContinuousExp).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [Pi.mul_apply, norm_mul, norm_exp_neg_mul_real, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_primeIntegral_le_abs t
    rw [abs_of_pos ht'] at h1
    exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
  have hu'v : IntegrableOn ((fun t : ℝ => ((logWeightedPrimeSum2 (exp t) * exp (-t) - 1 : ℝ) : ℂ)) *
      fun t : ℝ => -Complex.exp (-s * t) / s) (Set.Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => rexp (-(s.re * t)) / ‖s‖) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 hs).div_const ‖s‖)
        (fun t _ => by simp only [neg_mul]) measurableSet_Ioi
    refine Integrable.mono' hb
      (((Complex.continuous_ofReal.comp continuous_normalized_prime_error).mul
        (hContinuousExp.neg.div_const s))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Pi.mul_apply, norm_mul, norm_div, norm_neg, norm_exp_neg_mul_real, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 := abs_normalized_prime_error_le_one t
    calc |logWeightedPrimeSum2 (exp t) * exp (-t) - 1| * (rexp (-(s.re * t)) / ‖s‖)
        ≤ 1 * (rexp (-(s.re * t)) / ‖s‖) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (exp_pos _).le hsn.le)
      _ = rexp (-(s.re * t)) / ‖s‖ := one_mul _
  have h0 : Tendsto ((fun t : ℝ => (logPrimeErrorPrimitive t : ℂ)) *
      fun t : ℝ => -Complex.exp (-s * t) / s) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous ((fun t : ℝ => (logPrimeErrorPrimitive t : ℂ)) *
        fun t : ℝ => -Complex.exp (-s * t) / s) := hContinuousCast.mul (hContinuousExp.neg.div_const s)
    have h := hc.tendsto 0
    simp only [Pi.mul_apply, logPrimeErrorPrimitive, intervalIntegral.integral_same,
      Complex.ofReal_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto ((fun t : ℝ => (logPrimeErrorPrimitive t : ℂ)) *
      fun t : ℝ => -Complex.exp (-s * t) / s) atTop (𝓝 0) := by
    have ha := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s.re hs).div_const ‖s‖
    rw [zero_div] at ha
    refine squeeze_zero_norm' ?_ ha
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Pi.mul_apply, norm_mul, norm_div, norm_neg, norm_exp_neg_mul_real, Complex.norm_real,
      Real.norm_eq_abs, rpow_one, neg_mul]
    have h1 := abs_primeIntegral_le_abs t
    rw [abs_of_nonneg ht] at h1
    calc |logPrimeErrorPrimitive t| * (rexp (-(s.re * t)) / ‖s‖) ≤ t * (rexp (-(s.re * t)) / ‖s‖) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (exp_pos _).le hsn.le)
      _ = t * rexp (-(s.re * t)) / ‖s‖ := by ring
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hExpAntideriv huv hu'v h0 hinf
  rw [h]
  have hCastProduct : ∀ t : ℝ, ((logWeightedPrimeSum2 (exp t) * exp (-t) - 1 : ℝ) : ℂ) *
      (-Complex.exp (-s * t) / s) =
      -(1 / s) * (((logWeightedPrimeSum2 (exp t) * exp (-t) - 1 : ℝ) : ℂ) * Complex.exp (-s * t)) :=
    fun t => by ring
  simp_rw [hCastProduct]
  rw [integral_const_mul]
  ring

theorem laplace_primeIntegrand_eq_sub_inv {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), ((logWeightedPrimeSum2 (exp t) * exp (-t) - 1 : ℝ) : ℂ) *
        Complex.exp (-s * t) =
      (∫ t in Set.Ioi (0 : ℝ), (logWeightedPrimeSum2 (exp t) : ℂ) * Complex.exp (-(s + 1) * t)) - 1 / s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hExpProductEq : ∀ t : ℝ, ((logWeightedPrimeSum2 (exp t) * exp (-t) - 1 : ℝ) : ℂ) * Complex.exp (-s * t) =
      (logWeightedPrimeSum2 (exp t) : ℂ) * Complex.exp (-(s + 1) * t) - Complex.exp (-s * t) := by
    intro t
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_one]
    rw [show -(s + 1) * (t : ℂ) = -(t : ℂ) + -s * t by ring, Complex.exp_add]
    ring
  have hE : IntegrableOn (fun t : ℝ => Complex.exp (-s * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using hs) 0
  have hP : IntegrableOn (fun t : ℝ => (logWeightedPrimeSum2 (exp t) : ℂ) * Complex.exp (-(s + 1) * t))
      (Set.Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => log 4 * rexp (-(s.re * t))) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 hs).const_mul (log 4))
        (fun t _ => by simp only [neg_mul]) measurableSet_Ioi
    refine Integrable.mono' hb ((Complex.continuous_ofReal.comp continuous_prime_log_sum_exp).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [norm_mul, norm_exp_neg_mul_real, Complex.norm_real,
      Real.norm_of_nonneg (prime_log_sum_exp_nonneg t)]
    have hReAddOne : (s + 1).re = s.re + 1 := by simp
    rw [hReAddOne]
    calc logWeightedPrimeSum2 (exp t) * rexp (-((s.re + 1) * t))
        ≤ log 4 * exp t * rexp (-((s.re + 1) * t)) :=
          mul_le_mul_of_nonneg_right (prime_log_sum_exp_le_log_four_mul_exp t) (exp_pos _).le
      _ = log 4 * rexp (-(s.re * t)) := by
          rw [mul_assoc, ← exp_add]
          congr 2
          ring
  simp_rw [hExpProductEq]
  rw [integral_sub hP hE, integral_exp_mul_complex_Ioi (by simpa using hs) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

end ZeroEstimates
