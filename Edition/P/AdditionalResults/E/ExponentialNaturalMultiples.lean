/- Reading edition
Shows that evaluating the scaled complex exponential at a natural multiple gives the
corresponding natural power of its value.
-/

import P.AdditionalResults.T.ThetaFunctionsWithRealCharacteristics

namespace Transcendence.K

open Complex ComplexConjugate
open MvPolynomial
variable {κ N : ℕ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem ex_nat_mul (t : ℂ) (n : ℕ) : ex (n * t) = ex t ^ n := by
  rw [ex, ex, ← exp_nat_mul, mul_left_comm]

end Transcendence.K
