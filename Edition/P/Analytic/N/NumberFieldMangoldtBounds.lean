/- Reading edition
Shows the number field von Mangoldt function is nonnegative, bounded by the degree times
the classical von Mangoldt function, dominates twisted Hecke coefficients in norm, and
equals the trivial twist.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.P.PrimeIdealNormBounds

namespace Deduction2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ChebyshevBounds

variable {K : Type*} [Field K] [NumberField K]

private lemma support_subset_smallNormPrimes {M : Type*} [AddCommMonoid M] (f : HeightOneSpectrum (𝓞 K) → ℕ → M)
    (n : ℕ) :
    (Function.support fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) ⊆
      ((finite_primes_absNorm_le (K := K) n).toFinset : Set (HeightOneSpectrum (𝓞 K))) := by
  intro v hWitness
  rw [Function.mem_support] at hWitness
  obtain ⟨k, hk, hTermNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hWitness
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  by_cases h : Ideal.absNorm v.asIdeal ^ k = n
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · simp [h] at hTermNeZero

private lemma two_le_abs_norm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, hN⟩ := absNorm_eq_prime_pow2 v
  rw [hN]
  calc 2 ≤ p := hp.two_le
    _ ≤ p ^ f := Nat.le_self_pow (by omega) _

private lemma log_abs_norm_nonneg2 (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
  Real.log_nonneg (by exact_mod_cast (by have := two_le_abs_norm v; omega :
    1 ≤ Ideal.absNorm v.asIdeal))

private lemma prime_power_log_sum_le_log_abs_norm (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      Real.log (Ideal.absNorm v.asIdeal) := by
  have h2 := two_le_abs_norm v
  have hLogNZero := log_abs_norm_nonneg2 v
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.filter (fun k => Ideal.absNorm v.asIdeal ^ k = n)
      (Finset.Icc 1 n)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact Nat.pow_right_injective h2 (ha.2.trans hb.2.symm)
  calc ((Finset.filter (fun k => Ideal.absNorm v.asIdeal ^ k = n)
      (Finset.Icc 1 n)).card : ℝ) * Real.log (Ideal.absNorm v.asIdeal)
      ≤ 1 * Real.log (Ideal.absNorm v.asIdeal) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hLogNZero
    _ = _ := one_mul _

theorem numberFieldMangoldt_nonneg (n : ℕ) : 0 ≤ numberFieldMangoldt K n := by
  unfold numberFieldMangoldt
  refine finsum_nonneg fun v => Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact log_abs_norm_nonneg2 v
  · exact le_rfl

theorem numberFieldMangoldt_le_degree_mul (n : ℕ) :
    numberFieldMangoldt K n ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  unfold numberFieldMangoldt
  rw [finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
    (support_subset_smallNormPrimes (fun v _ => Real.log (Ideal.absNorm v.asIdeal)) n)]
  have hNotFilter : ∀ v ∈ (finite_primes_absNorm_le (K := K) n).toFinset,
      v ∉ (finite_primes_absNorm_le (K := K) n).toFinset.filter
        (fun v : HeightOneSpectrum (𝓞 K) => n ∈ (Finset.Icc 1 n).image (fun k => Ideal.absNorm v.asIdeal ^ k)) →
      (∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) = 0 := by
    intro v hWitness hMem
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [ite_eq_right_iff]
    intro h
    exfalso
    apply hMem
    rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨hWitness, k, hk, h⟩
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hNotFilter]
  rcases ((finite_primes_absNorm_le (K := K) n).toFinset.filter
      (fun v : HeightOneSpectrum (𝓞 K) => n ∈ (Finset.Icc 1 n).image (fun k => Ideal.absNorm v.asIdeal ^ k))).eq_empty_or_nonempty
    with hS | ⟨v0, hvMem3⟩
  · rw [hS, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  obtain ⟨kIdx, hkMem, hImageEq3⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hvMem3).2
  rw [Finset.mem_Icc] at hkMem
  obtain ⟨p, f, hp, hf, hN⟩ := absNorm_eq_prime_pow2 v0
  have hn : n = p ^ (f * kIdx) := by rw [← hImageEq3, hN, pow_mul]
  have hΛ : ArithmeticFunction.vonMangoldt n = Real.log p := by
    rw [hn, ArithmeticFunction.vonMangoldt_apply_pow (Nat.mul_ne_zero (by omega) (by omega)),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [hΛ]
  refine (Finset.sum_le_sum fun v _ => prime_power_log_sum_le_log_abs_norm v n).trans (sum_log_abs_norm_le_finrank_mul_log p hp _ ?_)
  intro v hWitness
  obtain ⟨k, hk, hkEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hWitness).2
  rw [Finset.mem_Icc] at hk
  have hd : Ideal.absNorm v.asIdeal ∣ n := by
    rw [← hkEq]; exact dvd_pow_self _ (by omega)
  rw [hn] at hd
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp hd
  have h2 := two_le_abs_norm v
  have hiNe : i ≠ 0 := by
    rintro rfl
    rw [hi, pow_zero] at h2
    omega
  rw [hi]
  exact dvd_pow_self p hiNe

end ChebyshevBounds

namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

theorem norm_twistedMangoldt_le (c : HeckeCharacter K) (n : ℕ) :
    ‖c.twistedMangoldt n‖ ≤ ChebyshevBounds.numberFieldMangoldt K n := by
  classical
  unfold twistedMangoldt ChebyshevBounds.numberFieldMangoldt
  rw [finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0)
    (ChebyshevBounds.support_subset_smallNormPrimes
      (fun v k => c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) n),
    finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
    (ChebyshevBounds.support_subset_smallNormPrimes (fun v _ => Real.log (Ideal.absNorm v.asIdeal)) n)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
  have hLogNZero := ChebyshevBounds.log_abs_norm_nonneg2 v
  split_ifs
  · rw [norm_mul, norm_pow, Complex.norm_of_nonneg hLogNZero]
    exact mul_le_of_le_one_left hLogNZero (pow_le_one₀ (norm_nonneg _) (c.norm_le_one _))
  · simp

theorem trivialCharacter_twistedMangoldt_eq (n : ℕ) : (trivialValue K).twistedMangoldt n = ChebyshevBounds.numberFieldMangoldt K n := by
  classical
  unfold twistedMangoldt ChebyshevBounds.numberFieldMangoldt
  rw [finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        (trivialValue K).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0)
    (ChebyshevBounds.support_subset_smallNormPrimes
      (fun v k => (trivialValue K).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) n),
    finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
    (ChebyshevBounds.support_subset_smallNormPrimes (fun v _ => Real.log (Ideal.absNorm v.asIdeal)) n)]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · show (1 : ℂ) ^ k * _ = _
    rw [one_pow, one_mul]
  · simp

end HeckeCharacter

end Deduction2
