/- Reading edition
Splits the number field von Mangoldt function into a count of prime ideals of norm n times
log n plus higher prime-power contributions, bounds the remainder, and relates cumulative
counts to the prime counting function.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.P.PrimeIdealNormBounds
import P.Analytic.N.NumberFieldMangoldtBounds

namespace Deduction2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ChebyshevBounds

noncomputable def primeNormCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ({v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n}.ncard : ℝ)

variable {K : Type} [Field K] [NumberField K]

private lemma two_le_abs_norm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, h⟩ := absNorm_eq_prime_pow2 v
  rw [h]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private noncomputable def higherPowerPart (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ k ∈ Finset.Ioc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private lemma higherPowerPart_nonneg (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ higherPowerPart n v := by
  unfold higherPowerPart
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

private lemma sum_split_first_power (n : ℕ) (hn : 1 ≤ n) (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if Ideal.absNorm v.asIdeal = n then Real.log n else 0) + higherPowerPart n v := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons, pow_one]
  unfold higherPowerPart
  congr 1
  split_ifs with h
  · rw [h]
  · rfl

private lemma numberFieldMangoldt_eq_finite_sum (n : ℕ) :
    numberFieldMangoldt K n = ∑ v ∈ (finite_primes_absNorm_le (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold numberFieldMangoldt
  apply finsum_eq_sum_of_support_subset
  intro v hWitness
  rw [Function.mem_support] at hWitness
  obtain ⟨k, hk, hTermNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hWitness
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at hTermNeZero with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · exact absurd rfl hTermNeZero

private lemma primeNormCount_eq_card_filter (n : ℕ) (B : ℕ) (hB : n ≤ B) :
    primeNormCount K n = (((finite_primes_absNorm_le (K := K) B).toFinset.filter
      (fun v => Ideal.absNorm v.asIdeal = n)).card : ℝ) := by
  unfold primeNormCount
  rw [← Set.ncard_coe_finset]
  congr 2
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
  constructor
  · intro h
    exact ⟨h ▸ hB, h⟩
  · intro h
    exact h.2

private lemma numberFieldMangoldt_eq_count_log_add (n : ℕ) :
    numberFieldMangoldt K n = primeNormCount K n * Real.log n +
      ∑ v ∈ (finite_primes_absNorm_le (K := K) n).toFinset, higherPowerPart n v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold numberFieldMangoldt higherPowerPart
    simp
  rw [numberFieldMangoldt_eq_finite_sum, Finset.sum_congr rfl (fun v _ => sum_split_first_power n hn v),
    Finset.sum_add_distrib, primeNormCount_eq_card_filter n n le_rfl]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem primeNormCount_zero_one : primeNormCount K 0 = 0 ∧ primeNormCount K 1 = 0 := by
  have key : ∀ n : ℕ, n < 2 → primeNormCount K n = 0 := by
    intro n hn
    unfold primeNormCount
    have : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have := two_le_abs_norm v
      omega
    rw [this, Set.ncard_empty, Nat.cast_zero]
  exact ⟨key 0 (by norm_num), key 1 (by norm_num)⟩

theorem mangoldt_sub_count_log_bounds (n : ℕ) :
    0 ≤ numberFieldMangoldt K n - primeNormCount K n * Real.log n ∧
      numberFieldMangoldt K n - primeNormCount K n * Real.log n ≤
        Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  constructor
  · rw [numberFieldMangoldt_eq_count_log_add n, add_sub_cancel_left]
    exact Finset.sum_nonneg fun v _ => higherPowerPart_nonneg n v
  · have h1 : 0 ≤ primeNormCount K n * Real.log n :=
      mul_nonneg (by unfold primeNormCount; positivity) (Real.log_natCast_nonneg n)
    linarith [numberFieldMangoldt_le_degree_mul (K := K) n]

theorem numberFieldMangoldt_prime_eq (p : ℕ) (hp : p.Prime) :
    numberFieldMangoldt K p = primeNormCount K p * Real.log p := by
  rw [numberFieldMangoldt_eq_count_log_add p]
  have : ∀ v : HeightOneSpectrum (𝓞 K), higherPowerPart p v = 0 := by
    intro v
    unfold higherPowerPart
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    split_ifs with h
    · have := Nat.Prime.eq_one_of_pow (h ▸ hp)
      omega
    · rfl
  simp [this]

theorem sum_primeNormCount_eq_primeCount (x : ℝ) (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, primeNormCount K n = (primeIdealCount (K := K) Set.univ x : ℝ) := by
  classical
  set S := (finite_primes_absNorm_le (K := K) ⌊x⌋₊).toFinset with hS
  have hc : primeIdealCount (K := K) Set.univ x = S.card := by
    unfold primeIdealCount
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, hS, Set.Finite.coe_toFinset]
    exact (Nat.le_floor_iff hx).symm
  rw [hc, Finset.card_eq_sum_card_fiberwise (f := fun v => Ideal.absNorm v.asIdeal)
    (t := Finset.Iic ⌊x⌋₊), Nat.cast_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [primeNormCount_eq_card_filter n ⌊x⌋₊ (Finset.mem_Iic.mp hn)]
  · intro v hWitness
    have hv' : v ∈ S := Finset.mem_coe.mp hWitness
    rw [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv'
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hv')

end ChebyshevBounds

end Deduction2
