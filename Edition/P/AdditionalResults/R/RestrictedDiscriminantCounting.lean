/- Reading edition
Formulates a subpolynomial bound for counting fields of fixed degree whose absolute
discriminant is at most M and whose ramified primes divide a positive integer m ≤ M.
-/

import P.AdditionalResults.N.NumberFieldCountingConjectures

section

namespace CountingFields2
open NumberField Module

def GeneratorCountEstimates : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ m M : ℕ, 0 < m → m ≤ M →
  FiniteWithCardAtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ M ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C * (M : ℝ) ^ ε)

end CountingFields2
