/- Reading edition
Lifts local congruence invariance to periodicity modulo n⁶ of the global sieve coefficient
and of the weight wherever that coefficient is nonzero.
-/

module

public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

private theorem sixfold_order_pow_dvd_sixth_pow (n p : ℕ) :
    (p : ℤ) ^ (6 * n.factorization p) ∣ (n : ℤ) ^ 6 := by
  have h := pow_dvd_pow_of_dvd (Nat.ordProj_dvd n p) 6
  rw [← pow_mul, mul_comm] at h
  exact_mod_cast h

theorem global_periodicity_of_local : GlobalPeriodicityFromLocal := by
  intro hloc f hf n A B A' B' hA hB
  have hfac : ∀ p ∈ n.factorization.support,
      localSignedWeight p (n.factorization p) A B = localSignedWeight p (n.factorization p) A' B' ∧
        (localSignedWeight p (n.factorization p) A B ≠ 0 →
          localDiscriminantScale f p (n.factorization p) A B = localDiscriminantScale f p (n.factorization p) A' B') :=
    fun p hp ↦ hloc f hf p (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)) _
      A B A' B' (hA.of_dvd (sixfold_order_pow_dvd_sixth_pow n p))
      (hB.of_dvd (sixfold_order_pow_dvd_sixth_pow n p))
  refine ⟨Finsupp.prod_congr fun p hp ↦ (hfac p hp).1, fun hs ↦ ?_⟩
  unfold signedWeight Finsupp.prod at hs
  exact Finsupp.prod_congr fun p hp ↦ (hfac p hp).2 (Finset.prod_ne_zero_iff.mp hs p hp)

end ArithmeticResults.ConductorCount2
