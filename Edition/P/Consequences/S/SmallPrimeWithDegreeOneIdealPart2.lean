/- Reading edition
Finds a prime outside a prescribed finite set with a prime ideal of equal norm and an
explicit bound involving the field degree and discriminant.
-/

module
public import P.Consequences.S.SmallDegreeOnePrimeStatementPart2
public import P.AdditionalResults.B.BoundedDegreeOnePrimeAvoidance

@[expose] public section

namespace ArithmeticResults

theorem exists_small_prime_with_norm_eq : SmallSplitPrimeOutsideSet := by
  intro K _ _ S S₀ hS hSZero hsum
  obtain ⟨_, _, _, l, hl, hLogS, _, hlb, q, hq, hlq, hnorm, _⟩ :=
    exists_generator_and_small_prime (K := K) hS hSZero hsum
  exact ⟨l, hl, hLogS, hlb, q, hq, hlq, hnorm⟩

end ArithmeticResults
