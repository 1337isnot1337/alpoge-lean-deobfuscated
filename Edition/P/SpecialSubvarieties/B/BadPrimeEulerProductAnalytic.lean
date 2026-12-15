/- Reading edition
Shows the finite Euler product over primes dividing N equals the exponential of minus its
log L-series for positive real part, is entire, and does not vanish there.
-/

import Mathlib
import P.SpecialSubvarieties.D.DedekindZetaAuxiliaryFunctions
import P.SpecialSubvarieties.B.BadPrimeLSeriesLogarithm

namespace Deduction2

namespace PairBounds2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma finite_primes_containing_nat_cast2 (N : ℕ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h0 : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN
  refine (Ideal.finite_factors h0).subset ?_
  intro v hWitness
  exact Ideal.dvd_span_singleton.mpr hWitness

private lemma one_lt_abs_norm (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

private lemma norm_absNorm_cpow_neg_lt_one (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  have h1 := one_lt_abs_norm v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast h1
  · rw [Complex.neg_re]; linarith

private lemma one_sub_absNorm_cpow_ne_zero (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h' : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have := norm_absNorm_cpow_neg_lt_one v hs
  rw [h', norm_one] at this
  exact lt_irrefl _ this

private lemma badEulerProduct_eq_finset_prod (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    badEulerFactor N K s = ∏ v ∈ (finite_primes_containing_nat_cast2 (K := K) N hN).toFinset,
      (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  unfold badEulerFactor
  rw [finprod_eq_prod_of_mulSupport_subset (s := (finite_primes_containing_nat_cast2 (K := K) N hN).toFinset)]
  · apply Finset.prod_congr rfl
    intro v hWitness
    have hv' : (N : 𝓞 K) ∈ v.asIdeal := by simpa using hWitness
    simp only [hv', ↓reduceIte]
  · intro v hWitness
    simp only [Function.mem_mulSupport] at hWitness
    have hWitness : (N : 𝓞 K) ∈ v.asIdeal := by
      by_contra h'
      simp [h'] at hWitness
    rw [Set.Finite.coe_toFinset]
    exact hWitness

open scoped Classical in
private lemma finsum_neg_log_eq_finset_sum (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 K), if (N : 𝓞 K) ∈ v.asIdeal then
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 0) =
      ∑ v ∈ (finite_primes_containing_nat_cast2 (K := K) N hN).toFinset,
        -Complex.log (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  rw [finsum_eq_sum_of_support_subset (s := (finite_primes_containing_nat_cast2 (K := K) N hN).toFinset)]
  · apply Finset.sum_congr rfl
    intro v hWitness
    have hv' : (N : 𝓞 K) ∈ v.asIdeal := by simpa using hWitness
    simp only [hv', ↓reduceIte]
  · intro v hWitness
    simp only [Function.mem_support] at hWitness
    have hWitness : (N : 𝓞 K) ∈ v.asIdeal := by
      by_contra h'
      simp [h'] at hWitness
    rw [Set.Finite.coe_toFinset]
    exact hWitness

theorem badEulerProduct_eq_exp_neg_lSeries {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    badEulerFactor N K s =
      exp (-LSeries (fun n ↦ (badPrimeVonMangoldt N K n : ℂ) / (Real.log n : ℂ)) s) := by
  classical
  rw [lSeries_badPrime_eq_neg_log hN hs, finsum_neg_log_eq_finset_sum N hN s, badEulerProduct_eq_finset_prod N hN s,
    Finset.sum_neg_distrib, neg_neg, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro v _
  rw [Complex.exp_log (one_sub_absNorm_cpow_ne_zero v hs)]

theorem differentiable_badEulerProduct {N : ℕ} (hN : N ≠ 0) : Differentiable ℂ (badEulerFactor N K) := by
  have h : badEulerFactor N K = ∏ v ∈ (finite_primes_containing_nat_cast2 (K := K) N hN).toFinset,
      (fun s : ℂ ↦ 1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
    funext s
    rw [Finset.prod_apply, badEulerProduct_eq_finset_prod N hN s]
  rw [h]
  apply Differentiable.finsetProd
  intro v _
  have hAbsNormCastNe : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := by
    have := one_lt_abs_norm v
    exact_mod_cast (by omega : Ideal.absNorm v.asIdeal ≠ 0)
  exact (differentiable_const 1).sub (differentiable_id.neg.const_cpow (Or.inl hAbsNormCastNe))

theorem badEulerProduct_ne_zero {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) : badEulerFactor N K s ≠ 0 := by
  rw [badEulerProduct_eq_exp_neg_lSeries hN hs]
  exact Complex.exp_ne_zero _

end PairBounds2

end Deduction2
