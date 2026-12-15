/- Reading edition
Studies Frobenius-restricted von Mangoldt weights, showing they are nonnegative, equal
count times log at primes, dominated by the full Mangoldt weight, and relate to Frobenius
prime counts.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.P.PrimeIdealNormBounds
import P.Analytic.N.NumberFieldMangoldtBounds
import P.Analytic.F.FrobeniusCharacterWeightedCounts

namespace Deduction2
namespace Chebotarev

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma two_le_absNorm5 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, h⟩ := ChebyshevBounds.absNorm_eq_prime_pow2 v
  rw [h]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

open scoped Classical in
private lemma frobeniusPrimePowerWeight_eq_sum (σ : Gal(L/K)) (n : ℕ) :
    frobeniusPrimePowerWeight σ n = ∑ v ∈ (ChebyshevBounds.finite_primes_absNorm_le (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobeniusPrimes τ then
          Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold frobeniusPrimePowerWeight
  apply finsum_eq_sum_of_support_subset
  intro v hWitness
  rw [Function.mem_support] at hWitness
  obtain ⟨k, hk, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hWitness
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at hNonzero with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h.1
  · exact absurd rfl hNonzero

private lemma mangoldt_eq_finset_sum2 (n : ℕ) :
    ChebyshevBounds.numberFieldMangoldt K n = ∑ v ∈ (ChebyshevBounds.finite_primes_absNorm_le (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold ChebyshevBounds.numberFieldMangoldt
  apply finsum_eq_sum_of_support_subset
  intro v hWitness
  rw [Function.mem_support] at hWitness
  obtain ⟨k, hk, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hWitness
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at hNonzero with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · exact absurd rfl hNonzero

open scoped Classical in
private lemma frobeniusPrimeCount_eq_card_filter (σ : Gal(L/K)) (n B : ℕ) (hB : n ≤ B) :
    (frobeniusPrimeCountAtNorm σ n : ℝ) = (((ChebyshevBounds.finite_primes_absNorm_le (K := K) B).toFinset.filter
      (fun v => v ∈ frobeniusPrimes σ ∧ Ideal.absNorm v.asIdeal = n)).card : ℝ) := by
  unfold frobeniusPrimeCountAtNorm
  rw [← Set.ncard_coe_finset]
  congr 2
  ext v
  simp only [Set.mem_sep_iff, Set.mem_ofPred_eq, Finset.coe_filter,
    Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2 ▸ hB, h1, h2⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, h2⟩

open scoped Classical in
private lemma prime_power_sum_eq_first_add_higher2 (σ : Gal(L/K)) (n : ℕ) (hn : 1 ≤ n) (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobeniusPrimes τ then
        Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if v ∈ frobeniusPrimes σ ∧ Ideal.absNorm v.asIdeal = n then Real.log n else 0) +
      ∑ k ∈ Finset.Ioc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobeniusPrimes τ then
          Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons]
  congr 1
  simp only [pow_one, exists_eq_left]
  split_ifs with h1 h2 h2
  · rw [h1.1]
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · rfl

theorem frobeniusWeight_nonneg (σ : Gal(L/K)) (n : ℕ) : 0 ≤ frobeniusPrimePowerWeight σ n := by
  unfold frobeniusPrimePowerWeight
  refine finsum_nonneg fun v => Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem frobeniusWeight_prime (σ : Gal(L/K)) {p : ℕ} (hp : p.Prime) :
    frobeniusPrimePowerWeight σ p = (frobeniusPrimeCountAtNorm σ p : ℝ) * Real.log p := by
  classical
  rw [frobeniusPrimePowerWeight_eq_sum, frobeniusPrimeCount_eq_card_filter σ p p le_rfl, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [prime_power_sum_eq_first_add_higher2 σ p hp.one_lt.le v]
  have : (∑ k ∈ Finset.Ioc 1 p,
      if Ideal.absNorm v.asIdeal ^ k = p ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobeniusPrimes τ then
        Real.log (Ideal.absNorm v.asIdeal) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    split_ifs with h
    · have := Nat.Prime.eq_one_of_pow (h.1 ▸ hp)
      omega
    · rfl
  rw [this, add_zero]

theorem count_mul_log_le_frobeniusWeight (σ : Gal(L/K)) (n : ℕ) :
    (frobeniusPrimeCountAtNorm σ n : ℝ) * Real.log n ≤ frobeniusPrimePowerWeight σ n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using frobeniusWeight_nonneg σ 0
  rw [frobeniusPrimePowerWeight_eq_sum, frobeniusPrimeCount_eq_card_filter σ n n le_rfl, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [prime_power_sum_eq_first_add_higher2 σ n hn v]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => ?_)
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem frobeniusWeight_le_mangoldt (σ : Gal(L/K)) (n : ℕ) :
    frobeniusPrimePowerWeight σ n ≤ ChebyshevBounds.numberFieldMangoldt K n := by
  classical
  rw [frobeniusPrimePowerWeight_eq_sum, mangoldt_eq_finset_sum2]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun k _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.1 h2
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem galois_card_mul_weight_le (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * frobeniusPrimePowerWeight σ n ≤
      Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n := by
  have h1 := frobeniusWeight_le_mangoldt σ n
  have h2 := ChebyshevBounds.numberFieldMangoldt_le_degree_mul (K := K) n
  have hG : (Nat.card Gal(L/K) : ℝ) = Module.finrank K L := by
    rw [IsGalois.card_aut_eq_finrank]
  have hfr : (Module.finrank ℚ L : ℝ) = Module.finrank ℚ K * Module.finrank K L := by
    rw [← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul]
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  rw [hG, hfr]
  calc (Module.finrank K L : ℝ) * frobeniusPrimePowerWeight σ n
      ≤ Module.finrank K L * (Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = _ := by ring

private lemma absNorm_le_iff_le_floor (v : HeightOneSpectrum (𝓞 K)) (x : ℝ) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ x ↔ Ideal.absNorm v.asIdeal ≤ ⌊x⌋₊ := by
  rcases le_or_gt 0 x with hx | hx
  · exact (Nat.le_floor_iff hx).symm
  · have h2 := two_le_absNorm5 v
    rw [Nat.floor_of_nonpos hx.le]
    constructor
    · intro h
      have : (0 : ℝ) ≤ Ideal.absNorm v.asIdeal := Nat.cast_nonneg _
      linarith
    · intro h
      omega

theorem frobeniusPrimeCount_eq_sum (σ : Gal(L/K)) (x : ℝ) :
    (primeIdealCount (frobeniusPrimes σ) x : ℝ) = ∑ n ∈ Finset.Iic ⌊x⌋₊, (frobeniusPrimeCountAtNorm σ n : ℝ) := by
  classical
  set S := (ChebyshevBounds.finite_primes_absNorm_le (K := K) ⌊x⌋₊).toFinset.filter (fun v => v ∈ frobeniusPrimes σ)
    with hS
  have hc : primeIdealCount (frobeniusPrimes σ) x = S.card := by
    unfold primeIdealCount
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Set.mem_sep_iff, Set.mem_ofPred_eq, hS, Finset.coe_filter,
      Set.Finite.mem_toFinset, absNorm_le_iff_le_floor]
    exact and_comm
  rw [hc, Finset.card_eq_sum_card_fiberwise (f := fun v => Ideal.absNorm v.asIdeal)
    (t := Finset.Iic ⌊x⌋₊), Nat.cast_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [frobeniusPrimeCount_eq_card_filter σ n ⌊x⌋₊ (Finset.mem_Iic.mp hn), hS, Finset.filter_filter]
  · intro v hWitness
    have hv' : v ∈ S := Finset.mem_coe.mp hWitness
    rw [hS, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv'
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hv'.1)

end

end Chebotarev
end Deduction2
