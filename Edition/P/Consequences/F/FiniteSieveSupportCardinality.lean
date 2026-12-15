/- Reading edition
Shows that positive indices with nonzero sieve coefficient divide 36 times the cubed
absolute discriminant polynomial and bounds their count using three possible exponents per
prime.
-/

module

public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

private theorem prime_lt_five_eq_two_or_three {p : ℕ} (hp : p.Prime) (h : p < 5) :
    p = 2 ∨ p = 3 := by
  interval_cases p <;> first | omega | norm_num at hp

private theorem prime_dvd_thirty_six_lt_five {p : ℕ} (hp : p.Prime) (h : p ∣ 36) : p < 5 := by
  rcases hp.dvd_mul.1 (show p ∣ 2 ^ 2 * 3 ^ 2 by norm_num [h]) with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega

private theorem local_support_pow_dvd_disc_bound {A B : ℤ} (hD : discriminantForm A B ≠ 0) {p e : ℕ}
    (hp : p.Prime) (he : e ≠ 0) (hs : localSignedWeight p e A B ≠ 0) :
    p ^ e ∣ 36 * (discriminantForm A B).natAbs ^ 3 := by
  have := Fact.mk hp
  have hD' : (discriminantForm A B).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have hPowDvd : p ^ discriminantFactorValuation p A B ∣ (discriminantForm A B).natAbs := pow_padicValNat_dvd
  have hSmallPrime : p < 5 → p ^ 2 ∣ 36 := fun h5 => by
    rcases prime_lt_five_eq_two_or_three hp h5 with rfl | rfl <;> norm_num
  unfold localSignedWeight at hs
  by_cases h1 : e = 1
  · subst h1
    have hMinimalAt : IsLocalCorrectionPrime p A B := by
      by_contra h
      simp [h] at hs
    rw [pow_one]
    rcases hMinimalAt with h5 | ⟨h2, -⟩
    · exact ((dvd_pow_self p two_ne_zero).trans (hSmallPrime h5)).mul_right _
    · have hpDvdDisc2 : p ∣ (discriminantForm A B).natAbs :=
        Int.ofNat_dvd_left.1 ((dvd_pow_self _ two_ne_zero).trans h2)
      exact (hpDvdDisc2.trans (dvd_pow_self _ three_ne_zero)).mul_left _
  · simp only [he, h1, ↓reduceIte] at hs
    have hc : discriminantForm A B ≠ 0 ∧ IsLocalCorrectionPrime p A B ∧ IsLocallyFourthSixthPrimitive p A B ∧
        excessDiscriminantExponent p A B + 2 = e := by
      by_contra h
      simp [h] at hs
    obtain ⟨-, hMinimalAt, -, hk⟩ := hc
    have hle : e ≤ discriminantFactorValuation p A B + 2 := by
      rw [← hk, excessDiscriminantExponent]
      omega
    rcases hMinimalAt with h5 | ⟨h2, -⟩
    · calc p ^ e ∣ p ^ (2 + discriminantFactorValuation p A B) := pow_dvd_pow p (by omega)
        _ = p ^ 2 * p ^ discriminantFactorValuation p A B := pow_add _ _ _
        _ ∣ 36 * (discriminantForm A B).natAbs ^ 3 :=
          mul_dvd_mul (hSmallPrime h5) (hPowDvd.trans (dvd_pow_self _ three_ne_zero))
    · have h2' : 2 ≤ discriminantFactorValuation p A B :=
        (padicValNat_dvd_iff_le hD').1 (Int.ofNat_dvd_left.1 (by exact_mod_cast h2))
      calc p ^ e ∣ p ^ (discriminantFactorValuation p A B * 3) := pow_dvd_pow p (by omega)
        _ = (p ^ discriminantFactorValuation p A B) ^ 3 := pow_mul _ _ _
        _ ∣ (discriminantForm A B).natAbs ^ 3 := pow_dvd_pow_of_dvd hPowDvd 3
        _ ∣ 36 * (discriminantForm A B).natAbs ^ 3 := dvd_mul_left _ _

private theorem sieve_support_dvd_disc_bound {A B : ℤ} (hD : discriminantForm A B ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hs : signedWeight n A B ≠ 0) : n ∣ 36 * (discriminantForm A B).natAbs ^ 3 := by
  have hM : 36 * (discriminantForm A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.2 hD))
  refine (Nat.factorization_prime_le_iff_dvd (by omega) hM).1 fun p hp => ?_
  by_cases he : n.factorization p = 0
  · rw [he]
    exact Nat.zero_le _
  · have hloc := Finsupp.prod_ne_zero_iff.1 hs p (Finsupp.mem_support_iff.2 he)
    exact (hp.pow_dvd_iff_le_factorization hM).1 (local_support_pow_dvd_disc_bound hD hp he hloc)

private theorem local_support_card_le_three (p K : ℕ) (A B : ℤ) :
    ∑ e ∈ Finset.range (K + 1), (if localSignedWeight p e A B ≠ 0 then 1 else 0) ≤ 3 := by
  calc _ ≤ ∑ e ∈ Finset.range (K + 1), ((if e = 0 then 1 else 0) + (if e = 1 then 1 else 0) +
        (if e = excessDiscriminantExponent p A B + 2 then 1 else 0)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases hs : localSignedWeight p e A B = 0
        · simp [hs]
        · have : e = 0 ∨ e = 1 ∨ e = excessDiscriminantExponent p A B + 2 := by
            by_contra h
            simp only [not_or] at h
            exact hs (by simp [localSignedWeight, h.1, h.2.1, Ne.symm h.2.2])
          rcases this with rfl | rfl | rfl <;> simp [hs]
    _ ≤ 1 + 1 + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        gcongr <;> (rw [Finset.sum_ite_eq']; split_ifs <;> norm_num)

private theorem sieve_support_divisor_card_bound {A B : ℤ} (hD : discriminantForm A B ≠ 0)
    (hfac : DiscriminantFactorizationIdentities) (hDivisorAux : DivisorSumEulerProduct) :
    ((36 * (discriminantForm A B).natAbs ^ 3).divisors.filter fun n => signedWeight n A B ≠ 0).card ≤
      9 * 3 ^ (conductorAwayFromTwoThree A B).primeFactors.card := by
  set M := 36 * (discriminantForm A B).natAbs ^ 3 with hMDef
  have hD' : (discriminantForm A B).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have hM : M ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hD')
  set g : ℕ → ℕ → ℕ := fun p e => if localSignedWeight p e A B ≠ 0 then 1 else 0 with hg
  have hg0 : ∀ p, g p 0 = 1 := fun p => by simp [hg, localSignedWeight]
  have hcard : (M.divisors.filter fun n => signedWeight n A B ≠ 0).card =
      ∑ n ∈ M.divisors, n.factorization.prod g := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with hs
    · exact (Finset.prod_eq_one fun p hp => by simp [hg, Finsupp.prod_ne_zero_iff.1 hs p hp]).symm
    · obtain ⟨p, hp, hp0⟩ :
          ∃ p ∈ n.factorization.support, localSignedWeight p (n.factorization p) A B = 0 := by
        by_contra h
        push Not at h
        exact hs (Finsupp.prod_ne_zero_iff.2 h)
      exact (Finset.prod_eq_zero hp (by simp [hg, hp0])).symm
  have hsub : M.primeFactors ⊆ insert 2 (insert 3 (conductorAwayFromTwoThree A B).primeFactors) := by
    intro p hpMem
    obtain ⟨hp, hpdvd, -⟩ := Nat.mem_primeFactors.1 hpMem
    by_cases h5 : p < 5
    · rcases prime_lt_five_eq_two_or_three hp h5 with rfl | rfl <;> simp
    · have hpDvdDisc2 : p ∣ (discriminantForm A B).natAbs := by
        rcases hp.dvd_mul.1 hpdvd with hpDvd | hPowBound8
        · exact absurd (prime_dvd_thirty_six_lt_five hp hpDvd) h5
        · exact hp.dvd_of_dvd_pow hPowBound8
      have hFactorization : (conductorAwayFromTwoThree A B).factorization p = largePrimeConductorExponent p A B :=
        ((hfac A B hD).2 p hp).2.2.1
      have hpos : largePrimeConductorExponent p A B ≠ 0 := by
        simp only [largePrimeConductorExponent, h5, Int.ofNat_dvd_left.2 hpDvdDisc2, ↓reduceIte]
        split_ifs <;> norm_num
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, hFactorization]
      exact hpos
  calc (M.divisors.filter fun n => signedWeight n A B ≠ 0).card
      = ∏ p ∈ M.primeFactors, ∑ e ∈ Finset.range (M.factorization p + 1), g p e := by
        rw [hcard, hDivisorAux ℕ g hg0 M hM]
    _ ≤ 3 ^ M.primeFactors.card :=
        Finset.prod_le_pow_card _ _ _ fun p _ => local_support_card_le_three p _ A B
    _ ≤ 3 ^ (2 + (conductorAwayFromTwoThree A B).primeFactors.card) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        refine (Finset.card_le_card hsub).trans ?_
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_insert_le 3 (conductorAwayFromTwoThree A B).primeFactors
        omega
    _ = 9 * 3 ^ (conductorAwayFromTwoThree A B).primeFactors.card := by
        rw [pow_add]
        norm_num

theorem sieve_support_and_card_bound : SupportBoundFromFactorization := fun hfac hDivisorAux _ _ hD =>
  ⟨fun _ hn hs => sieve_support_dvd_disc_bound hD hn hs, sieve_support_divisor_card_bound hD hfac hDivisorAux⟩

end ArithmeticResults.ConductorCount2
