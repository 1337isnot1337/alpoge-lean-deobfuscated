/- Reading edition
Bounds the kth power of the divisor count by k raised to k·2ᵏ times the integer,
separating small and large prime factors.
-/

module
public import P.Consequences.E.EffectiveArithmeticCorollaryFramework

public section

namespace ArithmeticResults.EffectiveArithmeticCorollaries

open Finset

private theorem succ_pow_le_self_pow_mul_two_pow (k e : ℕ) (hk : 1 ≤ k) : (e + 1) ^ k ≤ k ^ k * 2 ^ e := by
  have h1 : e + 1 ≤ k * 2 ^ (e / k) := by
    have h2 : e / k + 1 ≤ 2 ^ (e / k) := Nat.lt_two_pow_self
    have h3 : e < k * (e / k + 1) := Nat.lt_mul_div_succ e hk
    exact (Nat.succ_le_of_lt h3).trans (Nat.mul_le_mul_left k h2)
  calc (e + 1) ^ k ≤ (k * 2 ^ (e / k)) ^ k := Nat.pow_le_pow_left h1 k
    _ = k ^ k * 2 ^ (e / k * k) := by rw [mul_pow, ← pow_mul]
    _ ≤ k ^ k * 2 ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self e k))

private theorem succ_pow_le_prime_power_with_factor {k p : ℕ} (e : ℕ) (hk : 1 ≤ k) (hp : 2 ≤ p) :
    (e + 1) ^ k ≤ (if p < 2 ^ k then k ^ k else 1) * p ^ e := by
  split_ifs with h
  · exact (succ_pow_le_self_pow_mul_two_pow k e hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp e))
  · calc (e + 1) ^ k ≤ (2 ^ e) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
      _ = (2 ^ k) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ 1 * p ^ e := by rw [one_mul]; exact Nat.pow_le_pow_left (not_lt.1 h) e

theorem divisor_count_power_bound3 : DivisorCountPowerBound2 := by
  intro k n hk hn
  have hnNonneg : n ≠ 0 := by omega
  have hcard : #{p ∈ n.primeFactors | p < 2 ^ k} ≤ 2 ^ k :=
    (card_le_card fun p hp => mem_range.2 (mem_filter.1 hp).2).trans_eq (card_range _)
  calc n.divisors.card ^ k = ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ k := by
        rw [Nat.card_divisors hnNonneg, prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2 ^ k then k ^ k else 1) * p ^ n.factorization p :=
        prod_le_prod' fun p hp => succ_pow_le_prime_power_with_factor _ hk (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (k ^ k) ^ #{p ∈ n.primeFactors | p < 2 ^ k} * n := by
        rw [prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one]
        congr 1
        exact Nat.prod_factorization_pow_eq_self hnNonneg
    _ ≤ k ^ (k * 2 ^ k) * n := by
        rw [pow_mul]
        exact Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by positivity) hcard)

end ArithmeticResults.EffectiveArithmeticCorollaries
