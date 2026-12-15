/- Reading edition
Derives explicit factorial, non-Wieferich and large prime factor bounds from the natural
abc inequality and combines them with the Fibonacci reduction.
-/

module
public import P.Consequences.C.ComputabilityOfExplicitBounds
public import P.Consequences.P.PolynomialLeadingPowerApproximation
public import P.Consequences.I.IntegerPolynomialEvaluationBounds
public import P.Consequences.E.ExplicitFactorialEquationReduction
public import P.Consequences.C.CountingNonWieferichPrimes
public import P.Consequences.L.LargePrimeFactorsOfPowerMinusOne

@[expose] public section

namespace ArithmeticResults.EffectiveArithmeticCorollaries

open StatementData

private theorem one_le_natural_inequality_constant {ε : ℝ} {K : ℕ} (hK : AbcInequalityAt ε K) : (1 : ℝ) ≤ K := by
  rcases Nat.eq_zero_or_pos K with rfl | h
  · have := hK 1 1 2 one_pos one_pos (by simp) rfl
    norm_num at this
  · exact_mod_cast h

theorem non_wieferich_bound_of_natural_abc {K : ℕ} (hK : AbcInequalityAt (1 / (((23 : ℕ) : ℝ) + 1)) K) :
    NonWieferichCountBound (84 + 24 * Nat.log 2 K) :=
  non_wieferich_count_reduction K
    (effective_non_wieferich_bound_at (by positivity) (one_le_natural_inequality_constant hK) hK)

theorem factorial_bound_of_natural_abc (hG : FactorialGrowthBound) {e K : ℕ}
    (hK : AbcInequalityAt (1 / (((2 * e + 3 : ℕ) : ℝ) + 1)) K) :
    FactorialEquationBound (e + 2) (factorialIndexBound K (e + 2)) :=
  factorial_equation_reduction hG polynomial_power_approximation polynomial_evaluation_bounds e K
    (effective_poly_factorial_bound_at (by positivity) hK)

theorem large_prime_bound_of_natural_abc (hτ : DivisorCountPowerBound2) {K : ℕ}
    (hK : AbcInequalityAt (1 / (((1 : ℕ) : ℝ) + 1)) K) : LargePrimeFactorBound (largePrimeThreshold2 K) :=
  large_prime_factor_reduction hτ K (effective_shifted_pow_radical_at (by positivity) hK)

theorem effective_bounds_of_natural_abc (hG : FactorialGrowthBound) (hFiniteFibre : FibonacciSimplePrimeReduction)
    (hτ : DivisorCountPowerBound2) {K : ℕ → ℕ} (hK : ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    EffectiveArithmeticBounds K :=
  effective_bounds_of_reductions hG polynomial_power_approximation polynomial_evaluation_bounds
    factorial_equation_reduction non_wieferich_count_reduction hFiniteFibre hτ
    large_prime_factor_reduction hK

end ArithmeticResults.EffectiveArithmeticCorollaries
