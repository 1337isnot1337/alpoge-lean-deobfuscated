/- Reading edition
Defines a log denominator multiplier and proves a conditional strict lower bound on
rational approximation errors. For an integer polynomial of degree at least two that
is irreducible over the rationals, a real root, and a positive denominator whose
logarithm clears the multiplier times one plus the log coefficient sum, the error
exceeds the denominator to the power negative two minus one over the precision
parameter plus one. The bound is delegated to an imported threshold theorem.
-/

import P.ExplicitBounds.E.ExplicitRationalApproximationBounds

namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues

def rothLogDenominatorMultiplier (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

theorem effective_roth_approximation (n : ℕ) (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (hy : 0 < y)
    (hC : rothLogDenominatorMultiplier f.natDegree n * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤
      Real.log y) :
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y| :=
  roth_bound_with_explicit_threshold _ n hf f rfl hirr α hα x y hy hC

end ArithBounds.RothTheorem2
