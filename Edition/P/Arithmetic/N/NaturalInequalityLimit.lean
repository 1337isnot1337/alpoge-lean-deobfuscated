/- Reading edition
Passes from inequalities at all reciprocal levels 1/(n + 1) to a limiting bound on a
sequence of natural numbers. Applies the result to the sequence importedIntegerConstant.
-/

import P.Arithmetic.E.ExplicitTowerConstantsPrimitiveRecursive
import P.Consequences.A.ArithmeticBoundsFromNaturalInequality
import P.Consequences.F.FactorialExponentialGrowthCutoff
import P.Consequences.E.ExplicitDivisorCountPowerBound
import P.Consequences.L.LargeSimpleFibonacciPrimeDivisors

namespace ArithmeticCore.Effective.NaturalLimit

open StatementData ArithmeticResults.EffectiveArithmeticCorollaries

theorem limit_of_natural_inequalities {K : ℕ → ℕ} (hK : ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) : EffectiveArithmeticBounds K :=
  effective_bounds_of_natural_abc factorial_growth_bound fibonacci_simple_prime_reduction divisor_count_power_bound3 hK

theorem limit_imported_constant : EffectiveArithmeticBounds ImportedConstants.importedIntegerConstant :=
  limit_of_natural_inequalities ImportedConstants.natural_inequality_holds

end ArithmeticCore.Effective.NaturalLimit
