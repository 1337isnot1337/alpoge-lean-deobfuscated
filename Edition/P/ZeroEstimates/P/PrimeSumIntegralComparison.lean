/- Reading edition
Compares a kernel integral against a smoothed prime sum with explicit error, derives the
box kernel gap from the truncated prime bound, and extracts exponential increment bounds
from the gap.
-/

module

public import P.ZeroEstimates.C.CutoffDerivativeSmoothedTransformIdentities

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology Set

theorem kernel_integral_le_prime_sum {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {N : ℕ}
    (hN : 1 ≤ N) :
    ∫ v in Ioi (Real.log x),
        (weightedKernel (Real.log x) v - weightedKernel (Real.log x') v) * logWeightedPrimeSum2 (rexp v) ≤
      ∑ p ∈ primesUpTo2 N, Real.log p *
          (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') +
        12 * Real.log 4 * x' / N := by
  have hprime : ∀ p ∈ primesUpTo2 N, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hP := continuous_prime_log_sum_exp
  have hQ := continuous_log_excess_sum (primesUpTo2 N)
  have hQUpper : ∀ v, logWeightedRampSum (primesUpTo2 N) v ≤ Real.log 4 * rexp v := fun v =>
    (log_excess_sum_le_prime_sum hprime v).trans (prime_log_sum_exp_le_log_four_mul_exp v)
  have hQEstimate := integrable_on_kernel_diff_mul hx hxx hQ (log_excess_sum_nonneg _) hQUpper
  have hg0 : ∀ v, 0 ≤ logWeightedPrimeSum2 (rexp v) - logWeightedRampSum (primesUpTo2 N) v := fun v =>
    sub_nonneg.2 (log_excess_sum_le_prime_sum hprime v)
  have hDiffUpper : ∀ v, logWeightedPrimeSum2 (rexp v) - logWeightedRampSum (primesUpTo2 N) v ≤ Real.log 4 * rexp v :=
    fun v => by linarith [prime_log_sum_exp_le_log_four_mul_exp v, log_excess_sum_nonneg (primesUpTo2 N) v]
  have hDiffEstimate := integrable_on_kernel_diff_mul hx hxx
    (g := fun v => logWeightedPrimeSum2 (rexp v) - logWeightedRampSum (primesUpTo2 N) v) (hP.sub hQ) hg0 hDiffUpper
  have hDiffZeroBelowLogN : ∀ v, v ≤ Real.log N → logWeightedPrimeSum2 (rexp v) - logWeightedRampSum (primesUpTo2 N) v = 0 := by
    intro v hWitness
    have hNRealPos : (0 : ℝ) < N := by exact_mod_cast hN
    have hExpVLtNSucc : rexp v < N + 1 := by
      have := (Real.exp_le_exp.2 hWitness).trans_eq (Real.exp_log hNRealPos)
      linarith
    rw [prime_log_sum_exp_eq_ramp_sum hExpVLtNSucc, logWeightedRampSum, sub_self]
  have hsplit : ∫ v in Ioi (Real.log x),
      (weightedKernel (Real.log x) v - weightedKernel (Real.log x') v) * logWeightedPrimeSum2 (rexp v) =
      (∫ v in Ioi (Real.log x), (weightedKernel (Real.log x) v - weightedKernel (Real.log x') v) *
        logWeightedRampSum (primesUpTo2 N) v) +
      ∫ v in Ioi (Real.log x), (weightedKernel (Real.log x) v - weightedKernel (Real.log x') v) *
        (logWeightedPrimeSum2 (rexp v) - logWeightedRampSum (primesUpTo2 N) v) := by
    rw [← integral_add hQEstimate hDiffEstimate]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    ring
  rw [hsplit, weighted_kernel_diff_sum_eq_integral (fun p hp => (hprime p hp).pos) hx hxx]
  have htail := integral_kernel_diff_mul_le_div hx hxx (by exact_mod_cast hN) hg0 hDiffUpper hDiffZeroBelowLogN
  linarith

theorem boxKernelGap_of_truncatedBound {δ : ℝ} (hδ : δ ≤ 1) (h : boxKernelGapTruncated δ) : PrimeKernelDifferenceBound δ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C + 6 * Real.log 4, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with x hx hx1
  obtain ⟨x', hx', Z, hZBound, hsum⟩ := hx
  refine ⟨x', hx', fun S hS => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxx : x ≤ x' := by linarith
  have hxPrimePos : 0 < x' := by linarith
  have hOneLeZ : 1 ≤ Z := by nlinarith
  have hZPos : 0 < Z := by linarith
  have hLogFourNonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hnn : ∀ p : ℕ, p.Prime → 0 ≤ Real.log p *
      (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') :=
    fun p hp => mul_nonneg (Real.log_natCast_nonneg p)
      (quartic_kernel_div_sub_nonneg hx1 hxx (by exact_mod_cast hp.pos))
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊Z⌋₊)]
  have hA : ∑ p ∈ S with p ≤ ⌊Z⌋₊, Real.log p *
      (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
      (fun p hp _ => hnn p (Finset.mem_filter.1 hp).2)
    obtain ⟨hpS, hZLtP⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 hZLtP, hS p hpS⟩
  have hFilteredPrime : ∀ p ∈ S.filter (fun p => ¬p ≤ ⌊Z⌋₊), p.Prime := fun p hp =>
    hS p (Finset.mem_filter.1 hp).1
  have hB : ∑ p ∈ S with ¬p ≤ ⌊Z⌋₊, Real.log p *
      (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') ≤
      12 * Real.log 4 * x' / Z := by
    rw [weighted_kernel_diff_sum_eq_integral (fun p hp => (hFilteredPrime p hp).pos) hx1 hxx]
    refine integral_kernel_diff_mul_le_div hx1 hxx hOneLeZ (log_excess_sum_nonneg _)
      (fun v => (log_excess_sum_le_prime_sum hFilteredPrime v).trans (prime_log_sum_exp_le_log_four_mul_exp v)) (fun v hWitness => ?_)
    refine Finset.sum_eq_zero fun p hp => ?_
    have hZLtP : Z < p := Nat.lt_of_floor_lt (not_le.1 (Finset.mem_filter.1 hp).2)
    have hLogZLtLogP : Real.log Z < Real.log p := Real.log_lt_log hZPos hZLtP
    rw [max_eq_right (by linarith), mul_zero]
  have hRatioLeDecay : 12 * Real.log 4 * x' / Z ≤ 6 * Real.log 4 * x ^ (-δ) := by
    have e1 : x' / Z ≤ 1 / (2 * x) := by
      rw [div_le_div_iff₀ hZPos (by positivity)]
      nlinarith
    have e2 : x⁻¹ ≤ x ^ (-δ) := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (-1 : ℝ) ≤ -δ)
      rwa [Real.rpow_neg_one] at this
    calc 12 * Real.log 4 * x' / Z = 12 * Real.log 4 * (x' / Z) := by ring
      _ ≤ 12 * Real.log 4 * (1 / (2 * x)) := by gcongr
      _ = 6 * Real.log 4 * x⁻¹ := by field_simp; ring
      _ ≤ 6 * Real.log 4 * x ^ (-δ) := by gcongr
  nlinarith

theorem exists_increment_bound_of_gap {δ : ℝ} (hDeltaLeOne6 : δ ≤ 1) (h : PrimeKernelDifferenceBound δ) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ∃ t' ≥ t + Real.log 2,
      smoothedKernelTransform t' - smoothedKernelTransform t ≤ C * rexp (-δ * t) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually hC, eventually_ge_atTop 0] with t ht hPos12
  obtain ⟨x', hx', hS⟩ := ht
  have hx1 : 1 ≤ rexp t := Real.one_le_exp hPos12
  have hx0 : 0 < rexp t := Real.exp_pos t
  have hxx : rexp t ≤ x' := by linarith
  have hxPrimePos : 0 < x' := by linarith
  refine ⟨Real.log x', ?_, ?_⟩
  · have h2 : Real.log (2 * rexp t) ≤ Real.log x' := Real.log_le_log (by positivity) hx'
    rw [Real.log_mul (by norm_num) hx0.ne', Real.log_exp] at h2
    linarith
  · have hLogExpBound := integral_cutoff_diff_eq_smoothed_diff hx1 hxx
    rw [Real.log_exp] at hLogExpBound
    have hbound : ∀ N : ℕ, 1 ≤ N → 4 * (Real.log x' - t) +
        (smoothedKernelTransform (Real.log x') - smoothedKernelTransform t) ≤
        4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ) + 12 * Real.log 4 * x' / N := by
      intro N hN
      have h1 := kernel_integral_le_prime_sum hx1 hxx hN
      rw [Real.log_exp, hLogExpBound] at h1
      have h2 := hS (primesUpTo2 N) (fun p hp => (Finset.mem_filter.1 hp).2)
      linarith
    have hlim : Tendsto (fun N : ℕ => 4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ) +
        12 * Real.log 4 * x' / N) atTop (𝓝 (4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ))) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (12 * Real.log 4 * x'))
    have hle := ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hbound)
    have hLogDivExp : Real.log (x' / rexp t) = Real.log x' - t := by
      rw [Real.log_div hxPrimePos.ne' hx0.ne', Real.log_exp]
    have hExpNegDeltaPow : rexp t ^ (-δ) = rexp (-δ * t) := by
      rw [Real.rpow_def_of_pos hx0, Real.log_exp]
      ring_nf
    rw [hLogDivExp, hExpNegDeltaPow] at hle
    linarith

end ZeroEstimates
