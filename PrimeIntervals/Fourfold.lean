import P.ZeroEstimates.C.ChebyshevThetaDyadicDifferenceBounds
import P.ZeroEstimates.P.PrimeLogSumOnFourfoldIntervals

/-! Original mathematics by Alpöge, Anonymous and Claude, shared by
project-zeros and project-zilber-pink. -/

namespace PrimeIntervals

open Filter ZeroEstimates ZeroEstimates.PrimeLogIntervalBounds

-- P.M34157 · lines 20–61 · adapted using P.M52725, line 11
theorem eventually_theta_gap : ∀ᶠ x : ℝ in atTop,
    x ≤ Chebyshev.theta (4 * x) - Chebyshev.theta x := by
  filter_upwards [eventually_ge_atTop (10 ^ 6 : ℝ)] with x hx
  exact self_le_theta_four_mul_sub_theta hx

/-- Subtracting θ(x) excludes a possible prime exactly at x. -/
theorem halfOpen {x : ℝ} (hx : 10 ^ 6 ≤ x) :
    x ≤ ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊4 * x⌋₊).filter Nat.Prime, Real.log p := by
  rw [sum_prime_log_Ioc_eq_theta_sub x (by linarith)]
  exact self_le_theta_four_mul_sub_theta hx

-- P.M52725 · lines 77–107 · adapted using P.M34157, line 13
theorem closedInterval {x : ℝ} (hx : 10 ^ 6 ≤ x) :
    x ≤ ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log p := by
  refine (halfOpen hx).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro p hp
    obtain ⟨⟨hleft, hright⟩, prime⟩ := Finset.mem_filter.mp hp |>.imp_left Finset.mem_Ioc.mp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hright),
      prime, (Nat.lt_of_floor_lt hleft).le⟩
  · exact fun p _ _ => Real.log_natCast_nonneg p

end PrimeIntervals
