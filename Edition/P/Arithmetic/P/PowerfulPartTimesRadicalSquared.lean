/- Reading edition
Proves that the powerful part of a positive integer times its squared radical is at most
its square by comparing prime exponents.
-/

module
public import P.Arithmetic.C.ConsecutivePowerfulPartProductBounds

public section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData

namespace PowerfulPartRadicalSquareBound

private theorem powerful_factor_mul_sq_le_pow_sq (p e : ℕ) (he : 1 ≤ e) :
    (if 2 ≤ e then p ^ e else 1) * p ^ 2 ≤ (p ^ e) ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · split_ifs <;> simp [Nat.zero_pow (by omega : 0 < e)]
  split_ifs with h2
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  · obtain rfl : e = 1 := by omega
    simp

private theorem powerful_part_eq_prod_ite (m : ℕ) :
    squarefullPart m = ∏ p ∈ m.primeFactors,
      (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) := by
  rw [squarefullPart, Finset.prod_filter]

end PowerfulPartRadicalSquareBound

open PowerfulPartRadicalSquareBound in
theorem powerful_part_mul_radical_sq_le : PowerfulPartRadicalSquareBound := by
  intro m hm
  have hFactorProd : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  calc squarefullPart m * abcRadical m ^ 2
      = ∏ p ∈ m.primeFactors,
          (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) * p ^ 2 := by
        rw [powerful_part_eq_prod_ite, abcRadical, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    _ ≤ ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 := by
        refine Finset.prod_le_prod fun p hp => powerful_factor_mul_sq_le_pow_sq p _ ?_
        exact (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm.ne'
          (Nat.dvd_of_mem_primeFactors hp))
    _ = m ^ 2 := by rw [Finset.prod_pow, hFactorProd]

end ArithmeticCore.ExplicitTowerInstances
