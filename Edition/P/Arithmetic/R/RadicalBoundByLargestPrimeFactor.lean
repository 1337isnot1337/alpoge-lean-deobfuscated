/- Reading edition
Bounds the radical of a natural number by four raised to its largest prime factor using
containment in an initial segment of primes.
-/

module
public import P.Arithmetic.S.ShiftedFactorialAndPowerPrimeBounds

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData ArithmeticResults

theorem radical_le_four_pow_largest_prime : RadicalFourPowLargestPrimeBound := by
  intro m
  have hsub : m.primeFactors ⊆ (Finset.range (largestPrimeFactor m + 1)).filter Nat.Prime := by
    intro p hp
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), Nat.prime_of_mem_primeFactors hp⟩
    exact Finset.le_sup (f := id) hp
  calc abcRadical m = ∏ p ∈ m.primeFactors, p := rfl
    _ ≤ ∏ p ∈ (Finset.range (largestPrimeFactor m + 1)).filter Nat.Prime, p :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => (Finset.mem_filter.1 hp).2.one_le
    _ = primorial (largestPrimeFactor m) := rfl
    _ ≤ 4 ^ largestPrimeFactor m := primorial_le_four_pow _

end ArithmeticCore.ExplicitTowerInstances
