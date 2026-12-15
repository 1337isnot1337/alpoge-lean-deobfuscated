/- Reading edition
Multiplies local bounds to show the absolute sieve coefficient is at most one and the
weight lies between zero and its positive index.
-/

module
public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

private lemma abs_local_sieve_coeff_le_one (p e : ℕ) (A B : ℤ) : |localSignedWeight p e A B| ≤ 1 := by
  unfold localSignedWeight
  split_ifs <;> simp

private lemma local_weight_pos (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : 0 < p) (e : ℕ) (A B : ℤ) :
    0 < localDiscriminantScale f p e A B := by
  unfold localDiscriminantScale
  split_ifs <;> positivity

private lemma local_weight_le_prime_pow (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : 1 ≤ p) (e : ℕ) (A B : ℤ) :
    localDiscriminantScale f p e A B ≤ (p : ℝ) ^ e := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold localDiscriminantScale
  split_ifs
  · exact one_le_pow₀ hp'
  all_goals
    exact (div_le_self (by positivity) (one_le_pow₀ hp')).trans
      (pow_le_pow_right₀ hp' (Nat.sub_le _ _))

theorem global_sieve_coeff_and_weight_bounds : SieveWeightBounds := by
  intro f n A B
  refine ⟨?_, fun hn => ⟨?_, ?_⟩⟩
  · rw [signedWeight, Finsupp.prod, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => abs_local_sieve_coeff_le_one p _ A B
  · rw [discriminantScale2, Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_pos fun p hp =>
      local_weight_pos f (Nat.prime_of_mem_primeFactors hp).pos _ A B
  · rw [discriminantScale2, Finsupp.prod, Nat.support_factorization]
    calc ∏ p ∈ n.primeFactors, localDiscriminantScale f p (n.factorization p) A B
        ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p :=
          Finset.prod_le_prod₀ (fun p hp => (local_weight_pos f
            (Nat.prime_of_mem_primeFactors hp).pos _ A B).le) fun p hp =>
            local_weight_le_prime_pow f (Nat.prime_of_mem_primeFactors hp).one_lt.le _ A B
      _ = n := by
        have h := Nat.prod_factorization_pow_eq_self (Nat.one_le_iff_ne_zero.mp hn)
        rw [Finsupp.prod, Nat.support_factorization] at h
        exact_mod_cast h

end ArithmeticResults.ConductorCount2
