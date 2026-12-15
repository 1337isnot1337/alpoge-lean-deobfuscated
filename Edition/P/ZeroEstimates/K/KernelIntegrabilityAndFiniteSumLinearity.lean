/- Reading edition
Establishes integrability on (0, ∞) for exponential-sum kernels against Lipschitz
functions and proves finite-sum linearity for the kernel transform, log-weighted prime
sums, and integrated deviations.
-/

module

public import P.ZeroEstimates.I.IntegratedPrimeDeviationRegularity

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology CompletedL

theorem integrableOn_expSum_mul_lipschitz {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u => (∑ k, a k * rexp (-r k * u)) * D (t + u)) (Set.Ioi 0) := by
  have h : IntegrableOn (fun u => ∑ k, a k * (rexp (-r k * u) * D (t + u))) (Set.Ioi 0) :=
    integrable_finsetSum _ fun k _ => (integrableOn_exponential_tail_kernel hD (hr k) ht).const_mul (a k)
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [Finset.sum_mul, mul_assoc]

theorem expKernelTransform_sum {ι : Type*} (s : Finset ι) {n : ℕ} {a r : Fin n → ℝ}
    {D : ι → ℝ → ℝ} {L : ι → NNReal} (hr : ∀ k, 0 < r k) (hD : ∀ i, LipschitzWith (L i) (D i))
    {t : ℝ} (ht : 0 ≤ t) :
    expKernelSumTransform a r (fun v => ∑ i ∈ s, D i v) t = ∑ i ∈ s, expKernelSumTransform a r (D i) t := by
  unfold expKernelSumTransform
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => integrableOn_expSum_mul_lipschitz hr (hD i) ht

theorem logWeightedPrimeSum_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ) (X : ℝ) :
    logWeightedPrimeSum (fun p => ∑ i ∈ s, a i p) X = ∑ i ∈ s, logWeightedPrimeSum (a i) X := by
  unfold logWeightedPrimeSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]

theorem integratedDeviation_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ)
    (α : ι → ℝ) (t : ℝ) :
    integratedDeviation (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, integratedDeviation (a i) (α i) t := by
  unfold integratedDeviation
  rw [← intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_norm_prime_sum_sub (a i) (α i)).intervalIntegrable 0 t]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [logWeightedPrimeSum_sum, Finset.sum_mul, Finset.sum_sub_distrib]

end ZeroEstimates
