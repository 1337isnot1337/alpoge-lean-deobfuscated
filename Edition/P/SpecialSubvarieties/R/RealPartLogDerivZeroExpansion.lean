/- Reading edition
For an entire function of order at most 3/2 with all zeros on Re s = 1/2, shows the real
part of its logarithmic derivative is a constant plus a multiplicity-weighted Poisson sum
over zeros.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.C.CompletedFunctionAnalyticConditions
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.Z.ZeroSumsForThreeHalvesOrderGrowth
import P.SpecialSubvarieties.D.DigammaSeriesAndGammaRLogDerivBound
import P.SpecialSubvarieties.H.HadamardRealPartLogDerivative
import P.SpecialSubvarieties.P.PoissonKernelZeroSumIdentity
import P.SpecialSubvarieties.L.LocalZeroCountBound

namespace Deduction2
namespace Core

open Complex

theorem re_logDeriv_eq_const_add_zero_sum (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : hasThreeHalvesOrderGrowth F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) :
    ∃ κ : ℝ, ∀ s : ℂ, F s ≠ 0 →
      (logDeriv F s).re = κ + zeroMultiplicitySumReal F (fun ρ => (s.re - 1 / 2) / ‖s - ρ‖ ^ 2) := by
  exact LocalZeroCount.re_logDeriv_eq_const_add_zero_sum F hF hG hz

theorem sum_zeros_poisson_eq_logDeriv_real {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, satisfiesAnalyticConditions (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : hasReflectedNormSymmetry (fun s => ∏ j ∈ S, F j s)) (σ t : ℝ) (hσ : 1 < σ) :
    ∑ j ∈ S, zeroMultiplicitySumReal (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) =
      ∑ j ∈ S, (completionLogDeriv (m j) (a j) (b j) (Q j) ((σ : ℂ) + (t : ℂ) * I) -
        LSeries (c j) ((σ : ℂ) + (t : ℂ) * I)).re := by
  exact LocalZeroCount.sum_zeros_poisson_eq_logDeriv_real S F c m a b Q hF hsym σ t hσ

theorem sum_zeros_near_height_le {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, satisfiesAnalyticConditions (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : hasReflectedNormSymmetry (fun s => ∏ j ∈ S, F j s)) (t : ℝ) :
    ∑ j ∈ S, zeroMultiplicitySumReal (F j) (fun ρ => 1 / (1 + (ρ.im - t) ^ 2)) ≤
      ∑ j ∈ S, (Real.log (Q j) + 3 * ((a j + b j + m j : ℕ) : ℝ) * (1 + Real.log (|t| + 2))) := by
  exact LocalZeroCount.sum_zeros_near_height_le S F c m a b Q hF hsym t

end Core
end Deduction2
