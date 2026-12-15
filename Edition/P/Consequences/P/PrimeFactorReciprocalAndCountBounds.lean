/- Reading edition
Bounds the sum of reciprocal squares of distinct prime factors by 3/4 and their number by
the binary logarithm of the positive integer.
-/

module
public import P.Consequences.E.EllipticIntegralityAndPrimitiveDivisors

@[expose] public section

namespace ArithmeticResults

private theorem sum_inv_sq_Icc_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 3 / 4 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have key : (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

private theorem sum_prime_factors_inv_sq_le (n : ℕ) :
    ∑ l ∈ n.primeFactors, (1 : ℝ) / (l : ℝ) ^ 2 ≤ 3 / 4 := by
  have hsub : n.primeFactors ⊆ Finset.Icc 2 n := fun p hp =>
    Finset.mem_Icc.2 ⟨(Nat.prime_of_mem_primeFactors hp).two_le, Nat.le_of_mem_primeFactors hp⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  rcases lt_or_ge n 2 with hn | hn
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    norm_num
  · have h := sum_inv_sq_Icc_le n hn
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith

private theorem card_prime_factors_le_logb_two (n : ℕ) (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ Real.logb 2 n := by
  have hTwoPowCardLe : 2 ^ n.primeFactors.card ≤ n :=
    (Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.le_logb_iff_rpow_le (by norm_num) hn', Real.rpow_natCast]
  exact_mod_cast hTwoPowCardLe

theorem prime_factor_sum_and_card_bounds : PrimeFactorSumBounds := fun n hn =>
  ⟨sum_prime_factors_inv_sq_le n, card_prime_factors_le_logb_two n hn⟩

end ArithmeticResults
