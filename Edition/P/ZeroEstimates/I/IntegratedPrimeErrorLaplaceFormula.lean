/- Reading edition
Proves that the integrated prime-sum remainder is Lipschitz on [0, ∞) and computes its
Laplace transform on the open right half-plane in terms of the prime Dirichlet series ∑
(log p) p^(-(s+1)).
-/

module

public import P.ZeroEstimates.I.IntegratedPrimeSumError
public import P.ZeroEstimates.L.LogarithmicPrimeSumCalculus
public import P.ZeroEstimates.P.PrimeIntegralDerivativeAndLaplace
public import P.ZeroEstimates.U.UnweightedPrimeSumLaplaceTransform

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

theorem exists_lipschitz_on_prime_integral :
    ∃ L : NNReal, LipschitzOnWith L logPrimeErrorPrimitive (Set.Ici 0) := by
  refine ⟨1, LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_⟩
  have hc := continuous_normalized_prime_error
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, logPrimeErrorPrimitive, logPrimeErrorPrimitive,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
    (f := fun u : ℝ => logWeightedPrimeSum2 (exp u) * exp (-u) - 1)
    fun u _ => by rw [Real.norm_eq_abs]; exact abs_normalized_prime_error_le_one u
  rw [Real.norm_eq_abs, one_mul] at hb
  exact hb

theorem laplace_transform_eq_prime_tsum {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (logPrimeErrorPrimitive t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ * ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-(s + 1))
        - 1 / s) := by
  rw [laplace_primeIntegral_eq_div_mul hs, laplace_primeIntegrand_eq_sub_inv hs,
    laplace_logPrimeSum_eq_tsum (w := s + 1) (by simp only [Complex.add_re, Complex.one_re]; linarith)]

end ZeroEstimates
