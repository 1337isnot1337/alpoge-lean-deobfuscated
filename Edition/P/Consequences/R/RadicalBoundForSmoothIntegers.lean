/- Reading edition
P.M30532 · How large can the radical be when all prime factors are small?

The radical rad(m) is the product of the distinct primes dividing m. If m ≠ 0 and every prime
divisor of m is at most y, the theorem gives rad(m) ≤ 4ʸ, whatever the size of m.

The primes dividing m form a subset of all primes up to y. Every prime is at least 1, so adding
the missing primes can only increase the product (source lines 14–19). The product of all primes
up to y is at most 4ʸ by the Mathlib theorem primorial_le_four_pow (line 20).

For m = 360 = 2³ · 3² · 5 and y = 5 the radical is 30, which is also the product of the primes
up to 5, and 4⁵ = 1024.

For m = n! one can take y = n. So n! grows faster than any fixed power of 4ⁿ while its radical
is at most 4ⁿ. P.M33532 and P.M75221 use this for n! + b and n! + 1 = m², and P.M96538 uses
the general form for sums a + b in which a, b and a + b have only small prime factors.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications
public import Mathlib.NumberTheory.Primorial

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem natural_radical_le_four_pow_of_smooth : SmoothRadicalBound := by
  intro m y _ hy
  calc abcRadical m = ∏ p ∈ m.primeFactors, p := rfl
    _ ≤ ∏ p ∈ Finset.range (y + 1) with p.Prime, p := by
        refine Finset.prod_le_prod_of_subset_of_one_le (fun p hp => ?_) fun p hp _ => ?_
        · have hp' := Nat.prime_of_mem_primeFactors hp
          exact Finset.mem_filter.2 ⟨Finset.mem_range_succ_iff.2
            (hy p hp' (Nat.dvd_of_mem_primeFactors hp)), hp'⟩
        · exact (Finset.mem_filter.1 hp).2.one_le
    _ ≤ 4 ^ y := primorial_le_four_pow y

end ArithmeticResults
