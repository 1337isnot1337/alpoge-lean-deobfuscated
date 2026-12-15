/- Reading edition
Bounds the squared radical of a positive integer by that integer times its small-prime
radical when every large prime divisor occurs at least twice.
-/

module
public import P.Consequences.A.ArithmeticProgressionPowerDefinitions

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem radical_sq_le_small_radical_mul {K m : ℕ} (hm : 0 < m)
    (h : ∀ p, p.Prime → K ≤ p → p ∣ m → p ^ 2 ∣ m) : abcRadical m ^ 2 ≤ smallPrimeRadical K m * m := by
  classical
  have hdvd : ∏ p ∈ m.primeFactors, (if p < K then p else p ^ 2) ∣ m := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpPow := Nat.dvd_of_mem_primeFactors hp
    split_ifs with hK
    · exact dvd_pow_self p (hpp.factorization_pos_of_dvd hm.ne' hpPow).ne'
    · exact pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hm.ne').1 (h p hpp (not_lt.1 hK) hpPow))
  have hsplit : ∏ p ∈ m.primeFactors, (if p < K then p else p ^ 2) =
      smallPrimeRadical K m * ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < K), p ^ 2 := by
    rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < K), smallPrimeRadical]
    congr 1
    · exact Finset.prod_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.1 hp).2
    · exact Finset.prod_congr rfl fun p hp => ite_eq_right (Finset.mem_filter.1 hp).2
  have hMemRadical : abcRadical m ^ 2 = smallPrimeRadical K m ^ 2 * ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < K), p ^ 2 := by
    rw [abcRadical, ← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < K), mul_pow, smallPrimeRadical,
      Finset.prod_pow]
  calc abcRadical m ^ 2 = smallPrimeRadical K m * ∏ p ∈ m.primeFactors, (if p < K then p else p ^ 2) := by
        rw [hMemRadical, hsplit]; ring
    _ ≤ smallPrimeRadical K m * m := Nat.mul_le_mul_left _ (Nat.le_of_dvd hm hdvd)

end ArithmeticResults
