/- Reading edition
Factors the absolute value of 4A³ + 27B² into a conductor product and quotient,
identifying their prime exponents and the large prime divisibility criterion.
-/

module

public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

private theorem disc_order_eq_factorization {p : ℕ} (hp : p.Prime) (A B : ℤ) :
    discriminantFactorValuation p A B = (discriminantForm A B).natAbs.factorization p := by
  rw [discriminantFactorValuation, padicValInt, Nat.factorization_def _ hp]

private theorem pow_dvd_disc_iff_le_order {A B : ℤ} {p : ℕ} (hp : p.Prime) (hD : discriminantForm A B ≠ 0)
    (k : ℕ) : (p : ℤ) ^ k ∣ discriminantForm A B ↔ k ≤ discriminantFactorValuation p A B := by
  rw [disc_order_eq_factorization hp, ← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hD),
    ← Int.natCast_dvd, Nat.cast_pow]

private theorem dvd_b_of_dvd_a_of_dvd_disc {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ A) (hD : (p : ℤ) ∣ discriminantForm A B) : (p : ℤ) ∣ B := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpDvdB : (p : ℤ) ∣ 27 * B ^ 2 := by
    simpa [discriminantForm] using dvd_sub hD (dvd_mul_of_dvd_right (dvd_pow hA three_ne_zero) 4)
  rcases hpz.dvd_or_dvd hpDvdB with h | h
  · have hpDvdTwentySeven : p ∣ 3 ^ 3 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hpDvdTwentySeven)
    omega
  · exact hpz.dvd_of_dvd_pow h

private theorem conductor_exponent_le_disc_order {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (hD : discriminantForm A B ≠ 0) : largePrimeConductorExponent p A B ≤ discriminantFactorValuation p A B := by
  unfold largePrimeConductorExponent
  split_ifs with h5 hNotDvd35 hA
  · exact Nat.zero_le _
  · rw [← pow_dvd_disc_iff_le_order hp hD]
    have hB := dvd_b_of_dvd_a_of_dvd_disc hp (not_lt.mp h5) hA hNotDvd35
    exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by norm_num)).trans
      (pow_dvd_pow_of_dvd hA 3)) 4) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB 2) 27)
  · rwa [← pow_dvd_disc_iff_le_order hp hD, pow_one]
  · exact Nat.zero_le _

private theorem conductor_product_factorization {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (hD : discriminantForm A B ≠ 0) :
    (conductorAwayFromTwoThree A B).factorization p = largePrimeConductorExponent p A B := by
  have hN : (discriminantForm A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have hPowIf (q : ℕ) : (if (q : ℤ) ∣ A then q ^ 2 else q) = q ^ (if (q : ℤ) ∣ A then 2 else 1) := by
    split_ifs <;> simp
  have hprime {q : ℕ} (hq : q ∈ (discriminantForm A B).natAbs.primeFactors.filter (5 ≤ ·)) : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  rw [conductorAwayFromTwoThree, Finset.prod_congr rfl fun q _ => hPowIf q,
    Nat.factorization_prod fun q hq => pow_ne_zero _ (hprime hq).ne_zero, Finsupp.finsetSum_apply,
    Finset.sum_congr rfl fun q hq => by rw [(hprime hq).factorization_pow, Finsupp.single_apply],
    Finset.sum_ite_eq']
  simp only [largePrimeConductorExponent, Finset.mem_filter, Nat.mem_primeFactors, ne_eq, hN, not_false_eq_true,
    and_true, Int.natCast_dvd, hp, true_and]
  by_cases h5 : p < 5
  · have hNotFive : ¬ 5 ≤ p := by omega
    simp [h5, hNotFive]
  · simp [h5, not_lt.mp h5]

private theorem conductor_product_dvd_disc {A B : ℤ} (hD : discriminantForm A B ≠ 0) :
    conductorAwayFromTwoThree A B ∣ (discriminantForm A B).natAbs := by
  have hN' : conductorAwayFromTwoThree A B ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => by
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
      split_ifs <;> positivity
  refine (Nat.factorization_le_iff_dvd hN' (Int.natAbs_ne_zero.mpr hD)).mp fun p => ?_
  by_cases hp : p.Prime
  · rw [conductor_product_factorization hp hD, ← disc_order_eq_factorization hp]
    exact conductor_exponent_le_disc_order hp hD
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem cube_dvd_sq_iff_sq_dvd {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    p ^ 3 ∣ m ^ 2 ↔ p ^ 2 ∣ m := by
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm), hp.pow_dvd_iff_le_factorization hm,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  omega

private theorem cube_dvd_disc_iff_sq_dvd_b {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ A) : (p : ℤ) ^ 3 ∣ discriminantForm A B ↔ (p : ℤ) ^ 2 ∣ B := by
  rw [discriminantForm, dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hA 3) 4)]
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  have hcop : (p ^ 3).Coprime 27 :=
    Nat.Coprime.pow_left 3 ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega) |>.pow_right 3)
  rw [← Nat.cast_pow, ← Nat.cast_pow, Int.natCast_dvd, Int.natCast_dvd, Int.natAbs_mul,
    Int.natAbs_pow, show Int.natAbs 27 = 27 from rfl, hcop.dvd_mul_left,
    cube_dvd_sq_iff_sq_dvd hp (Int.natAbs_ne_zero.mpr hB)]

private theorem local_condition_iff_quotient_pos {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hD : discriminantForm A B ≠ 0) : IsLocalCorrectionPrime p A B ↔ 1 ≤ excessDiscriminantExponent p A B := by
  have hdvd := pow_dvd_disc_iff_le_order hp hD
  have hnot : ¬ p < 5 := by omega
  simp only [IsLocalCorrectionPrime, excessDiscriminantExponent, largePrimeConductorExponent, hnot, false_or, ↓reduceIte]
  by_cases hNotDvd35 : (p : ℤ) ∣ discriminantForm A B
  · have h1 := (hdvd 1).mp (by rwa [pow_one])
    by_cases hA : (p : ℤ) ∣ A
    · have h2 : (p : ℤ) ^ 2 ∣ discriminantForm A B := by
        have := conductor_exponent_le_disc_order hp hD
        simp only [largePrimeConductorExponent, hnot, hNotDvd35, hA, ↓reduceIte] at this
        exact (hdvd 2).mpr this
      simp only [hNotDvd35, hA, ↓reduceIte, h2, true_and, forall_const, ← cube_dvd_disc_iff_sq_dvd_b hp h5 hA,
        hdvd]
      omega
    · simp only [hNotDvd35, hA, ↓reduceIte, IsEmpty.forall_iff, and_true, hdvd]
      omega
  · have h0 : discriminantFactorValuation p A B = 0 := by
      by_contra h
      have h1 := (hdvd 1).mpr (by omega)
      rw [pow_one] at h1
      exact hNotDvd35 h1
    simp only [hNotDvd35, ↓reduceIte, h0]
    exact iff_of_false (fun h => hNotDvd35 (dvd_of_mul_right_dvd (by simpa [pow_two] using h.1)))
      (by omega)

theorem disc_conductor_factorization : DiscriminantFactorizationIdentities := by
  intro A B hD
  have hdvd := conductor_product_dvd_disc hD
  refine ⟨Nat.mul_div_cancel' hdvd, fun p hp => ⟨?_, Nat.sub_add_cancel
    (conductor_exponent_le_disc_order hp hD), conductor_product_factorization hp hD,
    fun h5 => local_condition_iff_quotient_pos hp h5 hD⟩⟩
  rw [discriminantToLargeConductorRatio, Nat.factorization_div hdvd, Finsupp.tsub_apply,
    conductor_product_factorization hp hD, ← disc_order_eq_factorization hp, excessDiscriminantExponent]

end ArithmeticResults.ConductorCount2
