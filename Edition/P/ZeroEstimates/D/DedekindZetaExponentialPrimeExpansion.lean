/- Reading edition
Expresses the Dedekind zeta function of a number field on the half-plane of real part
above one as the exponential of a degree-one prime Dirichlet series plus a remainder
holomorphic past one half.
-/

module

public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import P.ZeroEstimates.D.DedekindZetaAsNaturalNumberDirichletSeries
public import P.ZeroEstimates.D.DedekindEulerRemainderAnalyticity
public import P.ZeroEstimates.P.PrimeNormIdealDirichletSeries

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology NumberField


theorem dedekindZeta_eq_exp_prime_sum (K : Type*) [Field K] [NumberField K] :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      dedekindZeta K w =
        Complex.exp (∑' p : Nat.Primes, (primesOfNormCount K p : ℂ) * (p : ℂ) ^ (-w) + h w) := by
  refine ⟨fun w ↦ ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, eulerFactorRemainder K P.1 w,
    eulerRemainder_tsum_differentiableOn K, fun w hw ↦ ?_⟩
  rw [← exp_tsum_log_eq_dedekindZeta K hw, ← tsum_prime_norm_term_eq_prime_sum K hw,
    ← (summable_prime_norm_term K hw).tsum_add (summable_eulerRemainder K (by linarith))]
  congr 1
  refine tsum_congr fun P ↦ ?_
  simp only [eulerFactorRemainder, primeNormTerm2]
  ring

end ZeroEstimates
