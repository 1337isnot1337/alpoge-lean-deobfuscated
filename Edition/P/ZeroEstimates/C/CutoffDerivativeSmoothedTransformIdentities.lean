/- Reading edition
Evaluates a cutoff-derivative integral in terms of the smoothed kernel transform and
deduces an exact increment formula for the difference of two exponentially weighted cutoff
integrals.
-/

module

public import P.ZeroEstimates.C.CutoffDerivativeExpansionAndIntegrability

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology Set

theorem integral_cutoffDeriv_eq_smoothed {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    ∫ v in Ioi t, cutoffDeriv T v * (v + logPrimeErrorPrimitive v) =
      smoothedKernelTransform T + 4 * T + ∫ u in Ioi (0 : ℝ), cutoffDeriv 0 u * u := by
  have hTNonneg : 0 ≤ T := ht.trans hT
  have hD := continuous_primeIntegral
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Set.Ioi_subset_Ioi hT)
    (fun v hWitness => by simp [cutoffDeriv_eq_zero_of_le (not_lt.1 hWitness.2)])]
  have hs := integral_Ioi_translate
    (fun u => cutoffDeriv T (u + T) * ((u + T) + logPrimeErrorPrimitive (u + T))) T
  simp only [sub_add_cancel] at hs
  rw [← hs]
  have hShiftedProductEq : ∀ u ∈ Ioi (0 : ℝ), cutoffDeriv T (u + T) * ((u + T) + logPrimeErrorPrimitive (u + T)) =
      cutoffDeriv 0 u * logPrimeErrorPrimitive (T + u) + T * cutoffDeriv 0 u +
        cutoffDeriv 0 u * u := by
    intro u _
    rw [cutoffDeriv_shift_eq, add_comm u T]
    ring
  have hShiftAbsBound : ∀ u, 0 ≤ u → |logPrimeErrorPrimitive (T + u)| ≤ T + 1 * u := by
    intro u hu
    have h := abs_primeIntegral_le_abs (T + u)
    have h2 : |T + u| = T + u := abs_of_nonneg (by linarith)
    rw [h2] at h
    linarith
  have hShiftProductIntegrable : IntegrableOn (fun u => cutoffDeriv 0 u * logPrimeErrorPrimitive (T + u)) (Ioi 0) :=
    integrable_on_cutoff_deriv_mul 0 le_rfl (by fun_prop) hShiftAbsBound
  have hMulOneIntegrable : IntegrableOn (fun u => cutoffDeriv 0 u * 1) (Ioi 0) :=
    integrable_on_cutoff_deriv_mul 0 le_rfl (f := fun _ => (1 : ℝ)) continuous_const
      (A := 1) (B := 0) (fun (u : ℝ) (_ : (0 : ℝ) ≤ u) => by simp)
  have hMulUIntegrable : IntegrableOn (fun u => cutoffDeriv 0 u * u) (Ioi 0) :=
    integrable_on_cutoff_deriv_mul 0 le_rfl (f := fun u => u) continuous_id'
      (A := 0) (B := 1) (fun (u : ℝ) (hu : (0 : ℝ) ≤ u) => by rw [abs_of_nonneg hu]; linarith)
  have hTMulIntegrable : IntegrableOn (fun u => T * cutoffDeriv 0 u) (Ioi 0) := by
    have h := hMulOneIntegrable.const_mul T
    simp only [mul_one] at h
    exact h
  rw [setIntegral_congr_fun measurableSet_Ioi hShiftedProductEq, integral_add
    (f := fun u => cutoffDeriv 0 u * logPrimeErrorPrimitive (T + u) + T * cutoffDeriv 0 u)
    (hShiftProductIntegrable.add hTMulIntegrable) hMulUIntegrable,
    integral_add hShiftProductIntegrable hTMulIntegrable, integral_const_mul, integral_cutoff_deriv_zero]
  have hS : ∫ u in Ioi (0 : ℝ), cutoffDeriv 0 u * logPrimeErrorPrimitive (T + u) =
      smoothedKernelTransform T := by
    unfold smoothedKernelTransform expKernelSumTransform
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [sum_exp_eq_cutoff_deriv_zero (le_of_lt hu)]
  rw [hS]
  ring

theorem integral_cutoff_diff_eq_smoothed_diff {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∫ v in Ioi (Real.log x),
        (weightedKernel (Real.log x) v - weightedKernel (Real.log x') v) * logWeightedPrimeSum2 (rexp v) =
      4 * (Real.log x' - Real.log x) +
        (smoothedKernelTransform (Real.log x') - smoothedKernelTransform (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have hLogXNonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hLogXLeLogXPrime : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hD := continuous_primeIntegral
  have hP := continuous_prime_log_sum_exp
  have c1 := continuous_cutoff (Real.log x)
  have c2 := continuous_cutoff (Real.log x')
  have hwt := integrable_on_kernel_diff_mul hx hxx hP prime_log_sum_exp_nonneg
    prime_log_sum_exp_le_log_four_mul_exp
  set t := Real.log x
  set t' := Real.log x'
  have huv : IntegrableOn (fun v => (cutoff t v - cutoff t' v) *
      (1 + (logWeightedPrimeSum2 (rexp v) * rexp (-v) - 1))) (Ioi t) := by
    refine IntegrableOn.congr_fun hwt (fun v _ => ?_) measurableSet_Ioi
    simp only [weightedKernel]
    ring
  have hb : ∀ v, 0 ≤ v → |v + logPrimeErrorPrimitive v| ≤ 0 + 2 * v :=
    fun v hWitness => abs_add_integrated_deviation_le hWitness
  have h1 := integrable_on_cutoff_deriv_mul t hLogXNonneg (f := fun v => v + logPrimeErrorPrimitive v)
    (by fun_prop) hb
  have h2 := integrable_on_cutoff_deriv_mul t' hLogXNonneg (f := fun v => v + logPrimeErrorPrimitive v)
    (by fun_prop) hb
  have hu'v : IntegrableOn (fun v => (cutoffDeriv t v - cutoffDeriv t' v) *
      (v + logPrimeErrorPrimitive v)) (Ioi t) := by
    refine (h1.sub h2).congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    ring
  have hcont : Continuous fun v => (cutoff t v - cutoff t' v) * (v + logPrimeErrorPrimitive v) := by
    fun_prop
  have hDiffProductTendsto : Tendsto (fun v => (cutoff t v - cutoff t' v) * (v + logPrimeErrorPrimitive v))
      (𝓝[>] t) (𝓝 0) := by
    have h := (hcont.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    simpa [cutoff_eq_zero_of_le le_rfl, cutoff_eq_zero_of_le hLogXLeLogXPrime] using h
  have hinf : Tendsto (fun v => (cutoff t v - cutoff t' v) * (v + logPrimeErrorPrimitive v))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun v : ℝ => 24 * rexp t' * (v ^ 1 * rexp (-v))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (24 * rexp t')
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with v hWitness
    obtain ⟨n0, n1⟩ := cutoff_diff_nonneg_le hLogXLeLogXPrime v
    have hbv := abs_add_integrated_deviation_le hWitness
    have hex : rexp (t' - v) = rexp t' * rexp (-v) := by rw [sub_eq_add_neg, Real.exp_add]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg n0]
    calc (cutoff t v - cutoff t' v) * |v + logPrimeErrorPrimitive v|
        ≤ (12 * rexp (t' - v)) * (0 + 2 * v) := mul_le_mul n1 hbv (abs_nonneg _) (by positivity)
      _ = 24 * rexp t' * (v ^ 1 * rexp (-v)) := by rw [hex]; ring
  have hIntegrationByParts := integral_Ioi_mul_deriv_eq_deriv_mul (a := t) (a' := 0) (b' := 0)
    (u := fun v => cutoff t v - cutoff t' v)
    (u' := fun v => cutoffDeriv t v - cutoffDeriv t' v)
    (v := fun v => v + logPrimeErrorPrimitive v)
    (v' := fun v => 1 + (logWeightedPrimeSum2 (rexp v) * rexp (-v) - 1))
    (fun v _ => (hasDerivAt_cutoff t v).sub (hasDerivAt_cutoff t' v))
    (fun v _ => (hasDerivAt_id' v).add (hasDerivAt_primeIntegral v))
    huv hu'v hDiffProductTendsto hinf
  beta_reduce at hIntegrationByParts
  have hlhs : ∫ v in Ioi t, (weightedKernel t v - weightedKernel t' v) * logWeightedPrimeSum2 (rexp v) =
      ∫ v in Ioi t, (cutoff t v - cutoff t' v) *
        (1 + (logWeightedPrimeSum2 (rexp v) * rexp (-v) - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [weightedKernel]
    ring
  have hsplit : ∫ v in Ioi t, (cutoffDeriv t v - cutoffDeriv t' v) *
      (v + logPrimeErrorPrimitive v) =
      (∫ v in Ioi t, cutoffDeriv t v * (v + logPrimeErrorPrimitive v)) -
        ∫ v in Ioi t, cutoffDeriv t' v * (v + logPrimeErrorPrimitive v) := by
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    ring
  rw [hlhs, hIntegrationByParts, hsplit, integral_cutoffDeriv_eq_smoothed hLogXNonneg le_rfl,
    integral_cutoffDeriv_eq_smoothed hLogXNonneg hLogXLeLogXPrime]
  ring

end ZeroEstimates
