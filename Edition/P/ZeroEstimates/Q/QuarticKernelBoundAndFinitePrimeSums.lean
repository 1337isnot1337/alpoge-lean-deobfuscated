/- Reading edition
Bounds the absolute value of the quartic kernel integral at y ∈ [0, e^t] by 4 + t for t ≥
0 and rewrites prime tsums with finite support as finite sums.
-/

module

public import P.ZeroEstimates.S.SmoothedDeviationExactKernelIdentity

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology Set

theorem abs_quarticKernelIntegral_le {y t : ℝ} (hy0 : 0 ≤ y) (hYLeExp : y ≤ rexp t) (ht : 0 ≤ t) :
    |quarticKernelIntegral y| ≤ 4 + t := by
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [integrated_kernel_eq_quartic_on_unit hy0 hy1, abs_le]
    have h2 : 0 ≤ y ^ 2 := sq_nonneg y
    have h3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
    have h32 : y ^ 3 ≤ y ^ 2 := by nlinarith
    have hyFourLeCube : y ^ 4 ≤ y ^ 3 := by nlinarith
    have h21 : y ^ 2 ≤ y := by nlinarith
    constructor <;> nlinarith
  · rw [integrated_kernel_eq_const_add_log hy1.le]
    have hLogYNonneg : 0 ≤ Real.log y := Real.log_nonneg hy1.le
    have hlt : Real.log y ≤ t := by
      rw [← Real.log_exp t]
      exact Real.log_le_log (by linarith) hYLeExp
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem tsum_primes_eq_finset_sum {a : ℕ → ℝ} (hfin : (Function.support a).Finite)
    (G : ℕ → ℝ) :
    ∑' p : Nat.Primes, a p * G p = ∑ n ∈ hfin.toFinset, if n.Prime then a n * G n else 0 := by
  rw [tsum_primes_eq_tsum_ite_prime fun n => a n * G n]
  refine tsum_eq_sum fun n hn => ?_
  have h : a n = 0 := by
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hn
  simp [h]

end ZeroEstimates
