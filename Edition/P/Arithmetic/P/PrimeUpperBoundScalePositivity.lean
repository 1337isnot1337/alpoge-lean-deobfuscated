/- Reading edition
Defines the assertion that a nonnegative real J must be positive whenever a prime q
satisfies q ≤ 2J¹⁰.
-/

import P.Arithmetic.L.LiftedConstraintStatements

namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory

def scalePosOfPrimeUpperBound : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J

end ArithmeticCore.E.LiftedConstraints
