/- Reading edition
Shows that when an entire function factors as a finite product of (z−ρ)^n times g, the
derivative of the logarithmic derivative of g equals that of F plus ∑ n/(s−ρ)².
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements

namespace Deduction2
namespace Core
namespace ZeroCount

open Complex Filter Topology Metric

theorem deriv_logDeriv_eq_add_zero_terms (F g : ℂ → ℂ) (hF : Differentiable ℂ F) (hg : Differentiable ℂ g)
    (Z : Finset ℂ) (n : ℂ → ℕ) (hfac : ∀ z : ℂ, F z = (∏ ρ ∈ Z, (z - ρ) ^ n ρ) * g z) (s : ℂ)
    (hs : F s ≠ 0) :
    deriv (logDeriv g) s = deriv (logDeriv F) s + ∑ ρ ∈ Z, (n ρ : ℂ) / (s - ρ) ^ 2 := by
  have hFactorization : F = (fun z => ∏ ρ ∈ Z, (z - ρ) ^ n ρ) * g := funext hfac
  have key : ∀ z, F z ≠ 0 →
      logDeriv F z = (∑ ρ ∈ Z, (n ρ : ℂ) / (z - ρ)) + logDeriv g z := by
    intro z hz
    rw [hfac z] at hz
    have hP : (∏ ρ ∈ Z, (z - ρ) ^ n ρ) ≠ 0 := left_ne_zero_of_mul hz
    have hGNeZero : g z ≠ 0 := right_ne_zero_of_mul hz
    have hFactorsNeZero : ∀ ρ ∈ Z, (z - ρ) ^ n ρ ≠ 0 := Finset.prod_ne_zero_iff.mp hP
    rw [hFactorization, logDeriv_mul (f := fun z => ∏ ρ ∈ Z, (z - ρ) ^ n ρ) z hP hGNeZero (by fun_prop) (hg z),
      logDeriv_fun_prod (f := fun ρ z => (z - ρ) ^ n ρ) hFactorsNeZero (fun ρ _ => by fun_prop)]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [logDeriv_fun_pow (f := fun z => z - ρ) (by fun_prop), logDeriv_apply]
    simp [div_eq_mul_inv]
  have hFEventuallyNeZero : ∀ᶠ z in 𝓝 s, F z ≠ 0 := hF.continuous.continuousAt.eventually_ne hs
  have heq : logDeriv F =ᶠ[𝓝 s] fun z => (∑ ρ ∈ Z, (n ρ : ℂ) / (z - ρ)) + logDeriv g z :=
    hFEventuallyNeZero.mono fun z hz => key z hz
  have hgs : g s ≠ 0 := by
    intro h0
    exact hs (by rw [hfac s, h0, mul_zero])
  have hPoleTermDeriv : ∀ ρ ∈ Z, HasDerivAt (fun z => (n ρ : ℂ) / (z - ρ))
      (-((n ρ : ℂ) / (s - ρ) ^ 2)) s := by
    intro ρ hρ
    by_cases hn : n ρ = 0
    · simp only [hn, Nat.cast_zero, zero_div, neg_zero]
      exact hasDerivAt_const s (0 : ℂ)
    · have hSubNeZero : s - ρ ≠ 0 := by
        intro h0
        apply hs
        rw [hfac s, Finset.prod_eq_zero hρ (by rw [h0, zero_pow hn]), zero_mul]
      have h1 : HasDerivAt (fun z => (n ρ : ℂ) / (z - ρ))
          ((0 * (s - ρ) - (n ρ : ℂ) * 1) / (s - ρ) ^ 2) s :=
        (hasDerivAt_const s (n ρ : ℂ)).div ((hasDerivAt_id' s).sub_const ρ) hSubNeZero
      convert h1 using 1
      ring
  have hsum := HasDerivAt.fun_sum hPoleTermDeriv
  have hlg : DifferentiableAt ℂ (logDeriv g) s := by
    have hd : DifferentiableAt ℂ (deriv g) s := (hg.analyticAt s).deriv.differentiableAt
    exact hd.div (hg s) hgs
  have h2 : HasDerivAt (fun z => (∑ ρ ∈ Z, (n ρ : ℂ) / (z - ρ)) + logDeriv g z)
      ((∑ ρ ∈ Z, -((n ρ : ℂ) / (s - ρ) ^ 2)) + deriv (logDeriv g) s) s :=
    hsum.add hlg.hasDerivAt
  rw [heq.deriv_eq, h2.deriv, Finset.sum_neg_distrib]
  ring

end ZeroCount
end Core
end Deduction2
