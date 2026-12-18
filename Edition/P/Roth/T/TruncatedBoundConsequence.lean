/- Reading edition
Shows the logarithmic contribution of primes outside a set vanishes when every prime divisor
of m lies in the set. The main result is a dichotomy. Either the logarithmic pair height is
below the stated threshold, or the assumed splitting bound gives the value bound with the
outside contribution equal to zero.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

namespace ArithmeticCore.Roth2
open MvPolynomial

theorem logPartOutside_eq_zero_of_primes_mem {S : Finset ℕ} {m : ℤ}
    (h : ∀ l : ℕ, l.Prime → l ∣ m.natAbs → l ∈ S) : logPartOutside S m = 0 := by
  unfold logPartOutside
  have hE : m.natAbs.primeFactors \ S = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro l hl
    exact h l (Nat.prime_of_mem_primeFactors hl) (Nat.dvd_of_mem_primeFactors hl)
  rw [hE, Finset.sum_empty]

theorem truncated_bound_consequence : truncatedBoundConsequence := by
  intro adm C hC n d t hn hd κ hκ F hF S hS x y hxy hm hPrimesMem
  by_cases hlt : Real.log (pairHeight x y) < (C n d t : ℝ) * (1 + Real.log (binaryCoeffNorm F))
  · exact Or.inl hlt
  · right
    have hB := hC n d t hn hd κ hκ F hF S hS x y hxy hm (not_lt.mp hlt)
    rw [logPartOutside_eq_zero_of_primes_mem hPrimesMem, zero_add] at hB
    exact hB

end ArithmeticCore.Roth2
