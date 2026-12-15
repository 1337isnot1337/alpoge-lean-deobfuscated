/- Reading edition
Combines local exponent bounds over prime factors to show that supported indices divide
36dJ³ and their scale weights are at most the primitive discriminant quotient J.
-/

module
public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

private theorem discriminant_scale (d : ℕ) (A B : ℤ) :
    discriminantForm ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = (d : ℤ) ^ 12 * discriminantForm A B := by
  unfold discriminantForm; ring

private theorem pow_dvd_coprime_pow_mul_iff {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (k m : ℕ)
    (X : ℤ) : (p : ℤ) ^ k ∣ (d : ℤ) ^ m * X ↔ (p : ℤ) ^ k ∣ X := by
  refine ⟨fun h => ?_, fun h => h.mul_left _⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) ((d : ℤ) ^ m) := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.pow k m ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)
  exact hcop.dvd_of_dvd_mul_left h

private theorem dvd_coprime_pow_mul_iff {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (m : ℕ) (X : ℤ) :
    (p : ℤ) ∣ (d : ℤ) ^ m * X ↔ (p : ℤ) ∣ X := by
  simpa using pow_dvd_coprime_pow_mul_iff hp hpd 1 m X

private theorem disc_order_scale_of_not_dvd {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (hD : discriminantForm A B ≠ 0) :
    discriminantFactorValuation p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = discriminantFactorValuation p A B := by
  have := Fact.mk hp
  have hd : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact hpd (dvd_zero p))
  have hnd : ¬ (p : ℤ) ∣ (d : ℤ) ^ 12 := by
    simpa using (dvd_coprime_pow_mul_iff hp hpd 12 1).not.mpr (by exact_mod_cast hp.not_dvd_one)
  rw [discriminantFactorValuation, discriminantFactorValuation, discriminant_scale, padicValInt.mul (pow_ne_zero _ hd) hD,
    padicValInt.eq_zero_of_not_dvd hnd, zero_add]

private theorem quotient_order_scale_of_not_dvd {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (hD : discriminantForm A B ≠ 0) :
    excessDiscriminantExponent p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = excessDiscriminantExponent p A B := by
  simp only [excessDiscriminantExponent, largePrimeConductorExponent, disc_order_scale_of_not_dvd hp hpd hD, discriminant_scale,
    dvd_coprime_pow_mul_iff hp hpd]

private theorem sieve_condition_of_coprime_scale {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (h : IsLocalCorrectionPrime p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B)) : IsLocalCorrectionPrime p A B := by
  simpa only [IsLocalCorrectionPrime, discriminant_scale, dvd_coprime_pow_mul_iff hp hpd,
    pow_dvd_coprime_pow_mul_iff hp hpd] using h

private theorem scaled_support_modulus_factorization {d J : ℕ} (hd : d ≠ 0) (hIndexJ : J ≠ 0) (p : ℕ) :
    (36 * d * J ^ 3).factorization p =
      (36 : ℕ).factorization p + d.factorization p + 3 * J.factorization p := by
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ hIndexJ),
    Nat.factorization_mul (by norm_num) hd, Nat.factorization_pow]
  simp

private theorem disc_quotient_ne_zero (hI : DiscriminantFactorizationIdentities) {A B : ℤ} (hD : discriminantForm A B ≠ 0) :
    discriminantToLargeConductorRatio A B ≠ 0 := by
  intro h
  have hAbsNormNeZero := (hI A B hD).1
  rw [h, mul_zero, eq_comm, Int.natAbs_eq_zero] at hAbsNormNeZero
  exact hD hAbsNormNeZero

private theorem local_scale_weight_nonneg (f : ℕ → ℤ → ℤ → ℕ) (p e : ℕ) (A B : ℤ) :
    0 ≤ localDiscriminantScale f p e A B := by
  unfold localDiscriminantScale
  split_ifs <;> positivity

private theorem scaled_local_exponent_and_factor_bounds (hI : DiscriminantFactorizationIdentities) (f : ℕ → ℤ → ℤ → ℕ) {d : ℕ} {A' B' : ℤ}
    (hd : 1 ≤ d) (hD : discriminantForm A' B' ≠ 0) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hs : localSignedWeight p e ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0) :
    e ≤ (36 * d * discriminantToLargeConductorRatio A' B' ^ 3).factorization p ∧
      localDiscriminantScale f p e ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≤
        (p : ℝ) ^ (discriminantToLargeConductorRatio A' B').factorization p := by
  obtain ⟨hJPrime, -, -, hErrorBound19⟩ := (hI A' B' hD).2 p hp
  have hIndexJ := disc_quotient_ne_zero hI hD
  have hM := scaled_support_modulus_factorization (by omega : d ≠ 0) hIndexJ p
  have hPowMono3 : p < 5 → 2 ≤ (36 : ℕ).factorization p := fun h5 => by
    rw [← hp.pow_dvd_iff_le_factorization (by norm_num)]
    interval_cases p <;> first | (norm_num at hp; done) | norm_num
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rcases Nat.lt_or_ge e 2 with hECase | hECase
  · obtain rfl : e = 1 := by omega
    have hSqrtPos : IsLocalCorrectionPrime p ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') := by
      by_contra h
      simp [localSignedWeight, h] at hs
    refine ⟨?_, by simpa [localDiscriminantScale] using one_le_pow₀ hp1⟩
    by_cases h5 : p < 5
    · have := hPowMono3 h5
      omega
    by_cases hpd : p ∣ d
    · have := (hp.dvd_iff_one_le_factorization (by omega)).mp hpd
      omega
    · have := (hErrorBound19 (by omega)).mp (sieve_condition_of_coprime_scale hp hpd hSqrtPos)
      omega
  · have hNonzero : ¬ (e = 0) ∧ ¬ (e = 1) := by omega
    simp only [localSignedWeight, hNonzero.1, hNonzero.2, ↓reduceIte] at hs
    split_ifs at hs with hc
    · obtain ⟨-, hSqrtPos, hReductionBound, hidx⟩ := hc
      have hpd : ¬ p ∣ d := by
        rintro ⟨k, rfl⟩
        exact hReductionBound ⟨Dvd.intro (k ^ 4 * A') (by push_cast; ring),
          Dvd.intro (k ^ 6 * B') (by push_cast; ring)⟩
      rw [quotient_order_scale_of_not_dvd hp hpd hD, ← hJPrime]         at hidx
      refine ⟨?_, ?_⟩
      · by_cases h5 : p < 5
        · have := hPowMono3 h5
          omega
        · have := (hErrorBound19 (by omega)).mp (sieve_condition_of_coprime_scale hp hpd hSqrtPos)
          omega
      · simp only [localDiscriminantScale, show ¬ e < 2        by omega, ↓reduceIte]
        rw [← hidx, Nat.add_sub_cancel]
        exact div_le_self (by positivity) (one_le_pow₀ hp1)
    · exact absurd rfl hs

private theorem prod_prime_factor_powers_dvd (n : ℕ) {J : ℕ} (hIndexJ : J ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ J.factorization p ∣ J := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hIndexJ,
    Finsupp.prod_of_support_subset (s := n.primeFactors ∪ J.factorization.support) _
      Finset.subset_union_right _ fun _ _ => pow_zero _]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left

theorem scaled_support_from_factorization : ScaledSupportFromFactorization := by
  intro hI f d A' B' hd _ hD n hn hs
  have hIndexJ := disc_quotient_ne_zero hI hD
  rw [signedWeight, Finsupp.prod, Nat.support_factorization, Finset.prod_ne_zero_iff] at hs
  have hloc := fun p (hp : p ∈ n.primeFactors) =>
    scaled_local_exponent_and_factor_bounds hI f hd hD (Nat.prime_of_mem_primeFactors hp)
      (((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (by omega)).mp
        (Nat.dvd_of_mem_primeFactors hp)) (hs p hp)
  refine ⟨(Nat.factorization_le_iff_dvd (by omega)
    (mul_ne_zero (mul_ne_zero (by norm_num) (by omega)) (pow_ne_zero _ hIndexJ))).mp ?_, ?_⟩
  · rw [Finsupp.le_def]
    intro p
    by_cases hp : p ∈ n.primeFactors
    · exact (hloc p hp).1
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      simp [hp]
  · calc discriminantScale2 f n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')
        = ∏ p ∈ n.primeFactors,
            localDiscriminantScale f p (n.factorization p) ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') := by
          rw [discriminantScale2, Finsupp.prod, Nat.support_factorization]
      _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ (discriminantToLargeConductorRatio A' B').factorization p :=
          Finset.prod_le_prod₀ (fun p _ => local_scale_weight_nonneg f _ _ _ _) fun p hp => (hloc p hp).2
      _ ≤ discriminantToLargeConductorRatio A' B' := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hIndexJ) (prod_prime_factor_powers_dvd n hIndexJ)

end ArithmeticResults.ConductorCount2
