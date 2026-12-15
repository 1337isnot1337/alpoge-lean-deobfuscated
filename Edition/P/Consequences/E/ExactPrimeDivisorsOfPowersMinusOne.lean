/- Reading edition
P.M81851 · Why is a prime that divides aⁿ − 1 exactly once not a Wieferich prime?

Write aⁿ = 1 + pt. Since p² does not divide aⁿ − 1, p does not divide t (source lines 15–18).
This also excludes n = 0, where aⁿ − 1 = 0. The prime p cannot divide a, since it would then
divide 1 = aⁿ − pt (lines 24–29).

Suppose a^(p − 1) ≡ 1 modulo p². Raising to the power n gives (1 + pt)^(p − 1) ≡ 1 modulo p²
(lines 30–41). By the binomial theorem the left side is 1 + (p − 1)pt modulo p², because all
later terms contain p² (line 42). So p² divides (p − 1)pt, and p divides t or p − 1. Both
are impossible (lines 44–55).

For a = 2, n = 3 and p = 7 we have 2³ = 1 + 7. Then 8⁶ ≡ 1 + 6 · 7 = 43 modulo 49, so
2⁶ cannot be 1 modulo 49. Indeed 2⁶ ≡ 15.

The exponent n is arbitrary and need not be the order of a modulo p. P.M55954 applies this to
the primes found in P.M31451.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications
public import Mathlib.NumberTheory.Multiplicity

@[expose] public section

namespace ArithmeticResults

theorem exact_prime_dvd_pow_sub_one : SimpleDivisorNonWieferich := by
  intro a n p ha hp hdvd hsq
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hsq
  have hb : 1 ≤ a ^ n := Nat.one_le_pow _ _ (by omega)
  obtain ⟨t, ht⟩ := hdvd
  have hpNotDvd : ¬ p ∣ t := by
    rintro ⟨s, rfl⟩
    exact hsq ⟨s, by rw [ht]; ring⟩
  have hbt : (a : ℤ) ^ n = 1 + p * t := by
    have h := congrArg (fun m : ℕ => (m : ℤ)) ht
    push_cast [Nat.cast_sub hb] at h
    linarith
  refine ⟨fun hpa => ?_, fun hpDvd => ?_⟩
  · have h1 : (p : ℤ) ∣ (a : ℤ) ^ n := by exact_mod_cast dvd_pow hpa hn
    have h2 : (p : ℤ) ∣ 1 := by
      have : (1 : ℤ) = a ^ n - p * t := by linarith
      rw [this]
      exact dvd_sub h1 (dvd_mul_right _ _)
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h2)
  · have hw : (p : ℤ) ^ 2 ∣ (a : ℤ) ^ (p - 1) - 1 := by
      obtain ⟨q, hq⟩ : ∃ q, a ^ (p - 1) = p ^ 2 * q + 1 := by
        have h := Nat.div_add_mod (a ^ (p - 1)) (p ^ 2)
        rw [hpDvd] at h
        exact ⟨_, h.symm⟩
      refine ⟨q, ?_⟩
      have h := congrArg (fun m : ℕ => (m : ℤ)) hq
      push_cast at h
      linarith
    have hSqDvd : (p : ℤ) ^ 2 ∣ (1 + p * t) ^ (p - 1) - 1 := by
      rw [← hbt, ← pow_mul, mul_comm, pow_mul]
      simpa using hw.trans (sub_dvd_pow_sub_pow ((a : ℤ) ^ (p - 1)) 1 n)
    have hBinom := sq_dvd_add_pow_sub_sub ((p : ℤ) * t) 1 (p - 1)
    simp only [one_pow, one_mul] at hBinom
    have hMulDvd : (p : ℤ) * p ∣ p * (t * (p - 1 : ℕ)) := by
      have h := dvd_sub hSqDvd ((pow_dvd_pow_of_dvd (dvd_mul_right (p : ℤ) t) 2).trans hBinom)
      rw [← sq]
      convert h using 1
      ring
    have hpDvdProd : p ∣ t * (p - 1) := by
      exact_mod_cast (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp hMulDvd
    rcases hp.dvd_mul.mp hpDvdProd with h | h
    · exact hpNotDvd h
    · have := hp.two_le
      have := Nat.le_of_dvd (by omega) h
      omega

end ArithmeticResults
