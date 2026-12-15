/- Reading edition
Expresses the divisibility-dependent choice between p and p² as a prime power and uses a
coefficient recurrence with nonzero first coefficient to derive the stated conclusion.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma divisibility_choice_is_prime_power (x : ℤ) (p : ℕ) :
    ∃ k : ℕ, (if (p : ℤ) ∣ x then p ^ 2 else p) = p ^ k := by
  split_ifs
  · exact ⟨2, rfl⟩
  · exact ⟨1, (pow_one p).symm⟩

theorem prime_power_result_of_recurrence : LevelCriterionOfPrimeBounds := by
  intro hBadPrimeCoeff hPrimeCoeff hRecurrence W M f a _ hE hf
  obtain ⟨-, hAOne, hrec⟩ := hE
  have hAOneNe : a 1 ≠ 0 := by rw [hAOne]; exact one_ne_zero
  unfold curveWeightedRadical weightedRadical
  refine Finset.prod_dvd_of_isRelPrime ?_ ?_
  · intro p hp q hq hpq
    obtain ⟨k, hk⟩ := divisibility_choice_is_prime_power W.c₄ p
    obtain ⟨l, hl⟩ := divisibility_choice_is_prime_power W.c₄ q
    simp only [Function.onFun]
    rw [hk, hl, ← Nat.coprime_iff_isRelPrime]
    exact Nat.coprime_pow_primes k l (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hpq
  · intro p hp
    obtain ⟨hpp, hPDvdDisc, -⟩ := Nat.mem_primeFactors.1 hp
    have hdvd : (p : ℤ) ∣ W.Δ := Int.natCast_dvd.2 hPDvdDisc
    have hMulP : ∀ n, a (p * n) = primeTrace W p * a n := by
      intro n
      simp [hrec p n hpp, goodReductionIndicator, hdvd]
    have hBadCoeff := (hBadPrimeCoeff W p hpp).2 hdvd
    split_ifs with hc
    · simp only [hc, ↓reduceIte] at hBadCoeff
      have h0 : primeTrace W p = 0 := (pow_eq_zero_iff two_ne_zero).1 hBadCoeff
      exact hRecurrence M p f a hpp hf hAOneNe fun n => by rw [hMulP, h0, zero_mul]
    · exact hPrimeCoeff M p f a (primeTrace W p) hpp hf hAOneNe hMulP

end ArithmeticResults
