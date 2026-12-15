/- Reading edition
Decomposes every powerful number into a square times a cube by splitting each prime
exponent according to its parity.
-/

module
public import P.Arithmetic.P.PowerfulPairsAndCubeFullShifts

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData ArithmeticResults

namespace PowerfulSquareCubeDecomposition

theorem two_mul_half_remainder_add_three_mod_two {e : ℕ} (he : 2 ≤ e) : 2 * ((e - 3 * (e % 2)) / 2) + 3 * (e % 2) = e := by
  omega

theorem two_le_factorization_of_powerful {n p : ℕ} (hn : IsPowerful2 n) (hp : p ∈ n.primeFactors) :
    2 ≤ n.factorization p := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  exact (hpp.pow_dvd_iff_le_factorization hn.1.ne').1 (hn.2 p hpp hpd)

end PowerfulSquareCubeDecomposition

open PowerfulSquareCubeDecomposition in
theorem powerful_eq_square_mul_cube : PowerfulSquareCubeDecomposition := by
  intro n hn
  refine ⟨∏ p ∈ n.primeFactors, p ^ ((n.factorization p - 3 * (n.factorization p % 2)) / 2),
    ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2), ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.1.ne']
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm _ 2, mul_comm _ 3,
    two_mul_half_remainder_add_three_mod_two (two_le_factorization_of_powerful hn hp)]

end ArithmeticCore.ExplicitTowerInstances
