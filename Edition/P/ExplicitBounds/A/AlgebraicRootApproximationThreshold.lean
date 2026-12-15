/- Reading edition
Defines an explicit denominator threshold and proves a lower bound on rational
approximation errors for real roots of irreducible polynomials of degree at least two.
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
