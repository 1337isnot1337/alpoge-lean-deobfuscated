/- Reading edition
Converts a von Mangoldt weighted sum estimate into an explicit logarithmic integral
approximation with error at most 3√x(l + n log x)/2.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.E.ExplicitPrimeCountingErrorFunctions
import P.SpecialSubvarieties.P.PrimeCountVersusLogIntegral
import P.SpecialSubvarieties.E.ExceptionalRelationExplicitBound
import P.SpecialSubvarieties.S.SmallRangePrimeCountingBound

namespace Deduction2
namespace ExplicitEstimates

open Complex

theorem log_integral_error_of_weighted_bound (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k) (ha0 : a 0 = 0) (hAOne7 : a 1 = 0)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (hPrimeEq2 : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (hBLambdaNonneg : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ primeCountingErrorTerm l n 1 t + 2 * l * Real.log t) (x : ℝ) (hx : 2 ≤ x) :
    |∑ k ∈ Finset.Iic ⌊x⌋₊, a k - logarithmicIntegral x| ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  rcases le_or_gt x 3000 with h | h
  · exact abs_sum_sub_li_le_small_range a b l n hl hn ha ha0 hAOne7 hb hPrimeEq2 hBLambdaNonneg x hx h
  · have hSixteenLeX : (16 : ℝ) ≤ x := by linarith
    exact (prime_count_minus_li_bound                     a b l n hl hn ha ha0 hAOne7 hb hPrimeEq2 hBLambdaNonneg hψ x hSixteenLeX).trans
      (exceptionalRelationBound_le l                       n x hl hn h.le)

end ExplicitEstimates
end Deduction2
