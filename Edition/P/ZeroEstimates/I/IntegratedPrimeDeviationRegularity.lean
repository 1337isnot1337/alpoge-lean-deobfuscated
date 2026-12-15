/- Reading edition
Rewrites weighted prime-log sums on exponential scales as finite sums to prove continuity,
uniform deviation bounds, differentiability, linear growth, and 2-Lipschitz regularity of
the integrated deviation function.
-/

module

public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import P.ZeroEstimates.L.LogarithmicPrimeSumCalculus
public import P.ZeroEstimates.P.PrimeIntegralDerivativeAndLaplace

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

theorem log_weighted_prime_sum_exp_eq (a : ℕ → ℝ) {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    logWeightedPrimeSum a (exp u) = ∑ p ∈ primesUpTo2 N, a p * log p * max (u - log p) 0 := by
  rw [logWeightedPrimeSum, prime_sum_exp_eq_sum_log_cutoff hN]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by
    simp only [primesUpTo2, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact_mod_cast hp.1.1
  split_ifs with h
  · rw [log_div (exp_pos u).ne' hp0.ne', log_exp, max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith [not_le.mp h]), mul_zero]

theorem continuous_log_weighted_prime_sum_exp (a : ℕ → ℝ) :
    Continuous fun u : ℝ => logWeightedPrimeSum a (exp u) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  have hSumEventuallyEq : (fun v => ∑ p ∈ primesUpTo2 N, a p * log p * max (v - log p) 0) =ᶠ[𝓝 u]
      fun v => logWeightedPrimeSum a (exp v) := by
    filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v hWitness
    exact (log_weighted_prime_sum_exp_eq a (by linarith)).symm
  refine ContinuousAt.congr ?_ hSumEventuallyEq
  exact (continuous_finsetSum _ fun p _ =>
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).continuousAt

theorem log_weighted_prime_sum_exp_nonneg {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (u : ℝ) :
    0 ≤ logWeightedPrimeSum a (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [log_weighted_prime_sum_exp_eq a (by linarith)]
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (mul_nonneg (ha p) (log_natCast_nonneg p)) (le_max_right _ _)

theorem log_weighted_prime_sum_exp_le_one {a : ℕ → ℝ} (ha' : ∀ p, a p ≤ 1) (u : ℝ) :
    logWeightedPrimeSum a (exp u) ≤ logWeightedPrimeSum2 (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [log_weighted_prime_sum_exp_eq a (by linarith), prime_log_sum_exp_eq_ramp_sum (by linarith)]
  refine Finset.sum_le_sum fun p _ => ?_
  have h0 : 0 ≤ log (p : ℝ) * max (u - log p) 0 :=
    mul_nonneg (log_natCast_nonneg p) (le_max_right _ _)
  rw [mul_assoc]
  exact mul_le_of_le_one_left h0 (ha' p)

theorem abs_norm_prime_sum_sub_le_two {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (u : ℝ) :
    |logWeightedPrimeSum a (exp u) * exp (-u) - α| ≤ 2 := by
  have h1 := log_weighted_prime_sum_exp_nonneg ha u
  have h2 := (log_weighted_prime_sum_exp_le_one ha' u).trans (prime_log_sum_exp_le_log_four_mul_exp u)
  have he : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have hpos : 0 < exp (-u) := exp_pos _
  have h4 : log (4 : ℝ) < 2 := by
    have : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
    linarith [log_two_lt_d9]
  have hA : 0 ≤ logWeightedPrimeSum a (exp u) * exp (-u) := mul_nonneg h1 hpos.le
  have hB : logWeightedPrimeSum a (exp u) * exp (-u) ≤ log 4 := by
    calc logWeightedPrimeSum a (exp u) * exp (-u) ≤ log 4 * exp u * exp (-u) :=
          mul_le_mul_of_nonneg_right h2 hpos.le
      _ = log 4 := by rw [mul_assoc, he, mul_one]
  rw [abs_le]
  constructor <;> linarith

theorem abs_norm_prime_sum_sub_le_two_add_abs {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) (α u : ℝ) :
    |logWeightedPrimeSum a (exp u) * exp (-u) - α| ≤ 2 + |α| := by
  have h := abs_norm_prime_sum_sub_le_two ha ha' le_rfl zero_le_one u
  rw [sub_zero] at h
  calc |logWeightedPrimeSum a (exp u) * exp (-u) - α|
      ≤ |logWeightedPrimeSum a (exp u) * exp (-u)| + |α| := abs_sub _ _
    _ ≤ 2 + |α| := by linarith

theorem continuous_norm_prime_sum_sub (a : ℕ → ℝ) (α : ℝ) :
    Continuous fun u : ℝ => logWeightedPrimeSum a (exp u) * exp (-u) - α :=
  ((continuous_log_weighted_prime_sum_exp a).mul (continuous_exp.comp continuous_neg)).sub
    continuous_const

theorem has_deriv_at_integrated_deviation (a : ℕ → ℝ) (α t : ℝ) :
    HasDerivAt (integratedDeviation a α)
      (logWeightedPrimeSum a (exp t) * exp (-t) - α) t :=
  ((continuous_norm_prime_sum_sub a α).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem continuous_integrated_deviation (a : ℕ → ℝ) (α : ℝ) :
    Continuous (integratedDeviation a α) :=
  continuous_iff_continuousAt.2 fun t => (has_deriv_at_integrated_deviation a α t).continuousAt

theorem abs_integrated_deviation_le {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1)
    (α t : ℝ) : |integratedDeviation a α t| ≤ (2 + |α|) * |t| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 2 + |α|)
    (f := fun u : ℝ => logWeightedPrimeSum a (exp u) * exp (-u) - α)
    fun u _ => by rw [Real.norm_eq_abs]; exact abs_norm_prime_sum_sub_le_two_add_abs ha ha' α u
  simpa [integratedDeviation, Real.norm_eq_abs] using h

theorem lipschitz_integrated_deviation {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    LipschitzWith 2 (integratedDeviation a α) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hc := continuous_norm_prime_sum_sub a α
  rw [Real.dist_eq, Real.dist_eq, integratedDeviation, integratedDeviation,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 2)
    (f := fun u : ℝ => logWeightedPrimeSum a (exp u) * exp (-u) - α)
    fun u _ => by rw [Real.norm_eq_abs]; exact abs_norm_prime_sum_sub_le_two ha ha' hα hα' u
  rw [Real.norm_eq_abs] at hb
  simpa using hb

end ZeroEstimates
