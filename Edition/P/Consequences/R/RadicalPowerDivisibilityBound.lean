/- Reading edition
P.M02301 · Why is rad(n)ᵏ ≤ n when every prime of n divides it k times?

IsKFull k n says that n is positive and that pᵏ divides n for every prime p dividing n. The
claim is rad(n)ᵏ ≤ n.

Both sides are products over the primes of n. On the left each prime contributes pᵏ (source
line 12). On the right p contributes p^v, where v is its exponent in n (line 18). Line 17
turns "pᵏ divides n" into k ≤ v, which uses n ≠ 0, and the factors are then compared one
prime at a time (lines 13–16). For n = 72 = 2³ · 3² and k = 2 this reads 6² = 36 ≤ 72.

For k = 2 the bound says that a powerful number has radical at most its square root. This is
what contradicts a lower bound for the radical coming from abc, for instance in P.M01998 for
Fibonacci numbers.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData

theorem radical_pow_le_of_multiplicity : KFullRadicalPowerBound := by
  rintro k n ⟨hn, hSqfree⟩
  calc abcRadical n ^ k = ∏ p ∈ n.primeFactors, p ^ k := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      refine Finset.prod_le_prod fun p hp => ?_
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact Nat.pow_le_pow_right hp'.pos <|
        (hp'.pow_dvd_iff_le_factorization hn.ne').1 (hSqfree p hp' (Nat.dvd_of_mem_primeFactors hp))
    _ = n := Nat.prod_factorization_pow_eq_self hn.ne'

end ArithmeticResults
