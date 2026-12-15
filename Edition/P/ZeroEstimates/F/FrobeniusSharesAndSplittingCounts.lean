/- Reading edition
Shows Frobenius densities over unramified primes sum to one and form a share system, and
counts primes of norm p in subfields via Frobenius shares, giving the degree exactly for
totally split p.
-/

module

public import P.ZeroEstimates.I.IntermediateFieldFrobeniusCounting

@[expose] public section

namespace ZeroEstimates

open NumberField Ideal

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_frobeniusShare_eq_one {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) :
    ∑ c : L ≃ₐ[ℚ] L, frobeniusShare L c p = 1 := by
  have hPrimeSpec := card_primes_over_ne_zero (L := L) hp
  simp only [frobeniusShare, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← card_primes_over_eq_sum_frob_counts hp hd,
    div_self (Nat.cast_ne_zero.mpr hPrimeSpec)]

theorem frobeniusShare_isShare : isShareSystem (frobeniusShare L) := by
  refine ⟨fun c p => ?_, fun p => ?_, ?_⟩
  · unfold frobeniusShare
    split_ifs <;> positivity
  · by_cases h : p.Prime ∧ ¬ (p : ℤ) ∣ discr L
    · exact (sum_frobeniusShare_eq_one L h.1 h.2).le
    · simp only [frobeniusShare, h, ↓reduceIte, Finset.sum_const_zero]
      exact zero_le_one
  · refine (Nat.divisors (discr L).natAbs).finite_toSet.subset fun p hp => ?_
    obtain ⟨hpp, hs⟩ := hp
    have hd : (p : ℤ) ∣ discr L := by
      by_contra hd
      exact hs (sum_frobeniusShare_eq_one L hpp hd)
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr (discr_ne_zero L)⟩

open scoped Classical in
theorem primesOfNormCount_eq_share_sum (K : IntermediateField ℚ L) {p : ℕ} (hp : p.Prime)
    (hd : ¬ (p : ℤ) ∣ discr L) :
    (primesOfNormCount K p : ℝ) = Module.finrank ℚ L / Nat.card K.fixingSubgroup *
      ∑ c ∈ (Finset.univ.filter (· ∈ K.fixingSubgroup)), frobeniusShare L c p := by
  have := span_nat_prime_is_maximal hp
  obtain ⟨⟨P₀, hP₀⟩⟩ : Nonempty ((span {(p : ℤ)}).primesOver (𝓞 L)) := inferInstance
  have hg := card_primes_over_ne_zero (L := L) hp
  have hsum : ∑ c ∈ (Finset.univ.filter (· ∈ K.fixingSubgroup)), frobeniusShare L c p =
      (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P} : ℝ) /
      Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} := by
    simp only [frobeniusShare, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
    rw [← Finset.sum_div, ← Nat.cast_sum, ← card_filtered_primes_over_eq_sum hp hd (· ∈ K.fixingSubgroup)]
  have h1 : (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} : ℝ) *
      P₀.inertiaDeg ℤ = Module.finrank ℚ L := by
    exact_mod_cast card_primes_over_mul_inertia_deg hp hd hP₀
  have h2 : (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
      ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P} : ℝ) * P₀.inertiaDeg ℤ =
      primesOfNormCount K p * Nat.card K.fixingSubgroup := by
    exact_mod_cast card_frob_primes_mul_inertiaDeg_eq K hp hd hP₀
  have hH : (Nat.card K.fixingSubgroup : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have := hP₀.1
  have hf : (P₀.inertiaDeg ℤ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.inertiaDeg_pos P₀ ℤ).ne'
  have hg' : (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hg
  rw [hsum, ← h1]
  field_simp
  linear_combination -1 * h2

open scoped Classical in
theorem primesOfNormCount_galois {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) :
    (primesOfNormCount L p : ℝ) = if p ∈ splitPrimes L then (Module.finrank ℚ L : ℝ) else 0 := by
  have hg := card_primes_over_ne_zero (L := L) hp
  have hCountEqCard : frobeniusShare L 1 p =
      (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} : ℝ) /
      Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} := by
    simp only [frobeniusShare, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
  have hr : primesOfNormCount L p = Nat.card {P : Ideal (𝓞 L) //
      P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun P =>
      ⟨fun h => ⟨mem_primes_over_of_abs_norm_eq hp h.1 h.2,
        (one_is_arith_frob_iff_abs_norm_eq hp (mem_primes_over_of_abs_norm_eq hp h.1 h.2)).mpr h.2⟩,
       fun h => ⟨h.1.1, (one_is_arith_frob_iff_abs_norm_eq hp h.1).mp h.2⟩⟩)
  by_cases hex : ∃ P ∈ (span {(p : ℤ)}).primesOver (𝓞 L), IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P
  · obtain ⟨P₀, hP₀, h1⟩ := hex
    have hIdentityFrob : ∀ P ∈ (span {(p : ℤ)}).primesOver (𝓞 L), IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P := by
      intro P hP
      have := hP.1
      have := hP.2
      have := hP₀.1
      have := hP₀.2
      obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (span {(p : ℤ)}) P₀ P (L ≃ₐ[ℚ] L)
      have h2 := h1.conj τ
      rwa [mul_one, mul_inv_cancel, hτ] at h2
    have hFrobCard : Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} =
        Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun P => ⟨fun h => h.1, fun h => ⟨h, hIdentityFrob P h⟩⟩)
    have hsplit : p ∈ splitPrimes L :=
      ⟨hp, by rw [hCountEqCard, hFrobCard, div_self (Nat.cast_ne_zero.mpr hg)]⟩
    have hf : P₀.inertiaDeg ℤ = 1 :=
      Nat.pow_right_injective hp.two_le (((abs_norm_eq_pow_inertia_deg hP₀).symm.trans
        ((one_is_arith_frob_iff_abs_norm_eq hp hP₀).mp h1)).trans (pow_one p).symm)
    have hn := card_primes_over_mul_inertia_deg hp hd hP₀
    rw [hf, mul_one] at hn
    simp only [hsplit, ↓reduceIte]
    rw [hr, hFrobCard, hn]
  · have hr0 : Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} = 0 := by
      rw [Nat.card_eq_zero]
      left
      exact ⟨fun P => hex ⟨P.1, P.2.1, P.2.2⟩⟩
    have hns : p ∉ splitPrimes L := fun h => by
      have h2 := h.2
      rw [hCountEqCard, hr0, Nat.cast_zero, zero_div] at h2
      exact zero_ne_one h2
    simp only [hns, ↓reduceIte]
    rw [hr, hr0, Nat.cast_zero]

end ZeroEstimates
