/- Reading edition
Proves the Dirichlet convolution of twisted von Mangoldt values with Hecke coefficients
equals the coefficient times log n, using multiplicativity on ideal powers and prime
factorizations of norms.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.L.LogNormAsPrimePowerSum
import P.Analytic.P.PrimeIdealNormBounds

namespace Deduction2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

private lemma coeff_eq_sum_ideals_of_abs_norm_eq (c : HeckeCharacter K) (m : ℕ) :
    c.coeff m = ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) m).toFinset, c.toFun I := by
  rw [coeff, ← finsum_mem_eq_finite_toFinset_sum]
  rfl

private lemma toFun_pow (c : HeckeCharacter K) (I : Ideal (𝓞 K)) (k : ℕ) :
    c.toFun (I ^ k) = c.toFun I ^ k := by
  induction k with
  | zero => simpa [Ideal.one_eq_top] using c.map_top
  | succ k ih => rw [pow_succ, c.map_mul, ih, pow_succ]

private lemma two_le_abs_norm2 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, h⟩ := ChebyshevBounds.absNorm_eq_prime_pow2 v
  rw [h]
  calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf

private lemma twistedMangoldt_eq_finite_sum (c : HeckeCharacter K) {n d : ℕ} (hd : d ≠ 0) (hdn : d ≤ n) :
    c.twistedMangoldt d = ∑ v ∈ (ChebyshevBounds.finite_primes_absNorm_le (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = d then
        c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0 := by
  rw [twistedMangoldt, finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hdn) fun k hk hk' => ?_
    rw [if_neg]
    intro h
    simp only [Finset.mem_Icc, not_and, not_le] at hk hk'
    have h2 := two_le_abs_norm2 v
    have hlt : k < d := by
      calc k < 2 ^ k := Nat.lt_two_pow_self
        _ ≤ Ideal.absNorm v.asIdeal ^ k := Nat.pow_le_pow_left h2 k
        _ = d := h
    have := hk' hk.1
    omega
  · intro v hWitness
    rw [Function.mem_support] at hWitness
    obtain ⟨k, hk, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hWitness
    rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    have hAbsNormPowEqD : Ideal.absNorm v.asIdeal ^ k = d := by
      by_contra h
      exact hNonzero (if_neg h)
    have hkNe2 : k ≠ 0 := by
      simp only [Finset.mem_Icc] at hk
      omega
    calc Ideal.absNorm v.asIdeal ≤ d :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (hAbsNormPowEqD ▸ dvd_pow_self _ hkNe2)
      _ ≤ n := hdn

open scoped Classical in
private lemma log_eq_sum_prime_powers_of_abs_norm_eq {n : ℕ} (hn : n ≠ 0) (I : Ideal (𝓞 K)) (hI : Ideal.absNorm I = n) :
    Real.log n = ∑ v ∈ (ChebyshevBounds.finite_primes_absNorm_le (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n, if v.asIdeal ^ k ∣ I then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot] at hI
    exact hn hI.symm
  subst hI
  rw [ChebyshevBounds.log_abs_norm_eq_finsum_prime_powers I hI0, finsum_eq_sum_of_support_subset]
  intro v hWitness
  rw [Function.mem_support] at hWitness
  obtain ⟨k, hk, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hWitness
  have hdvd : v.asIdeal ^ k ∣ I := by
    by_contra h
    exact hNonzero (if_neg h)
  have hkNe2 : k ≠ 0 := by
    simp only [Finset.mem_Icc] at hk
    omega
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  have hd : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm I :=
    map_dvd Ideal.absNorm ((dvd_pow_self _ hkNe2).trans hdvd)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd

open scoped Classical in
private lemma sum_fiber_prime_power (c : HeckeCharacter K) {n : ℕ} (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset,
      (if v.asIdeal ^ k ∣ I then c.toFun I else 0) =
      if Ideal.absNorm v.asIdeal ^ k ∣ n then
        c.toFun v.asIdeal ^ k * c.coeff (n / Ideal.absNorm v.asIdeal ^ k) else 0 := by
  rw [← Finset.sum_filter]
  have hpos : 0 < Ideal.absNorm v.asIdeal ^ k := pow_pos (by have := two_le_abs_norm2 v; omega) k
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    subst hm
    rw [Nat.mul_div_cancel_left m hpos, coeff_eq_sum_ideals_of_abs_norm_eq, Finset.mul_sum, ← toFun_pow c v.asIdeal k]
    symm
    refine Finset.sum_bij (fun J _ => v.asIdeal ^ k * J) ?_ ?_ ?_ ?_
    · intro J hJMem
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hJMem ⊢
      exact ⟨by rw [_root_.map_mul, _root_.map_pow, hJMem], dvd_mul_right _ _⟩
    · intro J₁ _ J₂ _ h
      exact mul_left_cancel₀ (pow_ne_zero _ v.ne_bot) h
    · intro I hI
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hI
      obtain ⟨hIn, J, rfl⟩ := hI
      refine ⟨J, ?_, rfl⟩
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      rw [_root_.map_mul, _root_.map_pow] at hIn
      exact Nat.eq_of_mul_eq_mul_left hpos hIn
    · intro J _
      rw [c.map_mul]
  · rw [Finset.sum_eq_zero]
    intro I hI
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hI
    obtain ⟨hIn, hdvd⟩ := hI
    have hd := map_dvd Ideal.absNorm hdvd
    rw [_root_.map_pow, hIn] at hd
    exact absurd hd h

open scoped Classical in
theorem conv_twistedMangoldt_coeff_eq_log (c : HeckeCharacter K) (n : ℕ) :
    ∑ d ∈ n.divisors, c.twistedMangoldt d * c.coeff (n / d) = c.coeff n * (Real.log n : ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hNNeZero : n ≠ 0 := hn.ne'
  have key : ∀ v : HeightOneSpectrum (𝓞 K), ∀ k : ℕ,
      ∑ d ∈ n.divisors, (if Ideal.absNorm v.asIdeal ^ k = d then
        c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) * c.coeff (n / d) =
      ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset,
        c.toFun I * ((if v.asIdeal ^ k ∣ I then Real.log (Ideal.absNorm v.asIdeal) else 0 : ℝ) : ℂ) := by
    intro v k
    have h1 : ∀ I, c.toFun I *
        ((if v.asIdeal ^ k ∣ I then Real.log (Ideal.absNorm v.asIdeal) else 0 : ℝ) : ℂ) =
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * (if v.asIdeal ^ k ∣ I then c.toFun I else 0) := by
      intro I
      split_ifs <;> simp [mul_comm]
    simp_rw [h1]
    rw [← Finset.mul_sum, sum_fiber_prime_power c v k]
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Nat.mem_divisors, hNNeZero, ne_eq, not_false_eq_true, and_true]
    split_ifs <;> ring
  calc ∑ d ∈ n.divisors, c.twistedMangoldt d * c.coeff (n / d)
      = ∑ d ∈ n.divisors, ∑ v ∈ (ChebyshevBounds.finite_primes_absNorm_le (K := K) n).toFinset,
          ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = d then
            c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) *
              c.coeff (n / d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [twistedMangoldt_eq_finite_sum c (Nat.pos_of_mem_divisors hd).ne' (Nat.divisor_le hd),
          Finset.sum_mul]
        simp_rw [Finset.sum_mul]
    _ = ∑ v ∈ (ChebyshevBounds.finite_primes_absNorm_le (K := K) n).toFinset, ∑ k ∈ Finset.Icc 1 n,
          ∑ d ∈ n.divisors, (if Ideal.absNorm v.asIdeal ^ k = d then
            c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) *
              c.coeff (n / d) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ v ∈ (ChebyshevBounds.finite_primes_absNorm_le (K := K) n).toFinset, ∑ k ∈ Finset.Icc 1 n,
          ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset,
            c.toFun I * ((if v.asIdeal ^ k ∣ I then Real.log (Ideal.absNorm v.asIdeal) else 0 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => key v k
    _ = ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I *
          ((∑ v ∈ (ChebyshevBounds.finite_primes_absNorm_le (K := K) n).toFinset, ∑ k ∈ Finset.Icc 1 n,
            (if v.asIdeal ^ k ∣ I then Real.log (Ideal.absNorm v.asIdeal) else 0 : ℝ)) : ℂ) := by
        simp_rw [Finset.mul_sum]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset,
          c.toFun I * (Real.log n : ℂ) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hI
        rw [log_eq_sum_prime_powers_of_abs_norm_eq hNNeZero I hI]
        simp only [Complex.ofReal_sum]
    _ = c.coeff n * (Real.log n : ℂ) := by rw [coeff_eq_sum_ideals_of_abs_norm_eq, Finset.sum_mul]

end HeckeCharacter

end Deduction2
