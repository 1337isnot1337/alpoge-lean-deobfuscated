/- Reading edition
Rewrites the log-weighted coefficients over primes dividing N as a finite sum, proves
summability for positive real part, and identifies the L-series with a finite sum of
negative logarithms of Euler factors.
-/

import Mathlib
import P.SpecialSubvarieties.D.DedekindZetaAuxiliaryFunctions
import P.SpecialSubvarieties.L.LogEulerFactorDirichletSeries

namespace Deduction2

namespace PairBounds2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma finite_primes_containing_nat_cast2 (N : ℕ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h0 : (N : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hI : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact h0
  exact (Ideal.finite_factors hI).subset fun v hWitness => Ideal.dvd_span_singleton.mpr hWitness

private lemma two_le_abs_norm3 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

private lemma coeff_div_log_eq_sum_primes_containing (N : ℕ) (hN : N ≠ 0) (n : ℕ) :
    (badPrimeVonMangoldt N K n : ℂ) / (Real.log n : ℂ) =
      ∑ v ∈ (finite_primes_containing_nat_cast2 (K := K) N hN).toFinset, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then (1 / k : ℂ) else 0 := by
  classical
  have hB := finite_primes_containing_nat_cast2 (K := K) N hN
  unfold badPrimeVonMangoldt
  rw [finsum_eq_sum_of_support_subset (s := hB.toFinset)]
  · rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v hWitness => ?_
    have hNMem4 : (N : 𝓞 K) ∈ v.asIdeal := hB.mem_toFinset.mp hWitness
    rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hKPos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases h : Ideal.absNorm v.asIdeal ^ k = n
    · rw [ite_eq_left ⟨hNMem4, h⟩, ite_eq_left h]
      subst h
      have h2 := two_le_abs_norm3 v
      have hlt : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
        exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
      have hLogNe2 : Real.log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := (Real.log_pos hlt).ne'
      have hLogCNe : ((Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hLogNe2
      have hKNe : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
      field_simp
    · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]
      simp
  · intro v hWitness
    rw [Set.Finite.coe_toFinset]
    by_contra hNe34
    exact hWitness (Finset.sum_eq_zero fun k _ => ite_eq_right fun h' => hNe34 h'.1)

private lemma coeffs_eq_finite_sum (N : ℕ) (hN : N ≠ 0) :
    (fun n : ℕ ↦ (badPrimeVonMangoldt N K n : ℂ) / (Real.log n : ℂ)) =
      ∑ v ∈ (finite_primes_containing_nat_cast2 (K := K) N hN).toFinset, fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then (1 / k : ℂ) else 0 := by
  funext n
  rw [Finset.sum_apply]
  exact coeff_div_log_eq_sum_primes_containing N hN n

theorem lSeriesSummable_badPrimeCoeffs {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (fun n ↦ (badPrimeVonMangoldt N K n : ℂ) / (Real.log n : ℂ)) s := by
  rw [coeffs_eq_finite_sum N hN]
  exact LSeriesSummable.sum fun v _ => (hasSum_lSeries_prime_power_log (two_le_abs_norm3 v) hs).summable

open scoped Classical in
theorem lSeries_badPrime_eq_neg_log {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    LSeries (fun n ↦ (badPrimeVonMangoldt N K n : ℂ) / (Real.log n : ℂ)) s =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), if (N : 𝓞 K) ∈ v.asIdeal then
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 0 := by
  have hB := finite_primes_containing_nat_cast2 (K := K) N hN
  rw [coeffs_eq_finite_sum N hN,
    LSeries_sum fun v _ => (hasSum_lSeries_prime_power_log (two_le_abs_norm3 v) hs).summable,
    finsum_eq_sum_of_support_subset (s := hB.toFinset)]
  · refine Finset.sum_congr rfl fun v hWitness => ?_
    have hNMem4 : (N : 𝓞 K) ∈ v.asIdeal := hB.mem_toFinset.mp hWitness
    rw [ite_eq_left hNMem4]
    exact (hasSum_lSeries_prime_power_log (two_le_abs_norm3 v) hs).tsum_eq
  · intro v hWitness
    rw [Set.Finite.coe_toFinset]
    by_contra hNe34
    exact hWitness (ite_eq_right hNe34)

end PairBounds2

end Deduction2
