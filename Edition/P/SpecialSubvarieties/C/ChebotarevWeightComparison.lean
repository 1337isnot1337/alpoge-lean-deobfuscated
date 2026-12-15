/- Reading edition
Compares the Frobenius prime-power weight with real character-weighted coefficients,
showing the latter are real and dominate the former, with total excess bounded by twice
the log discriminant times log x.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.C.ChebotarevCharacterMoments
import P.SpecialSubvarieties.F.FrobeniusCharacterSumEvaluation
import P.SpecialSubvarieties.R.RamifiedPrimeDiscriminantBound
import P.SpecialSubvarieties.F.FrobeniusWeightedMangoldtCoefficients
import P.SpecialSubvarieties.S.SinglePowerLogSumBound
import P.SpecialSubvarieties.F.FrobeniusPrimePowerWeights
import P.SpecialSubvarieties.L.LogDiscriminantAndDegreeBounds

namespace Deduction2
namespace Chebotarev

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem log_absNorm_nonneg6 (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := Real.log_natCast_nonneg _

private theorem two_le_absNorm3 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, he⟩ := ChebyshevBounds.absNorm_eq_prime_pow2 v
  rw [he]
  exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)

private theorem sum_pow_eq_zero_of_lt {X : Type} [AddCommMonoid X] (a n : ℕ) (h : n < a)
    (f : ℕ → X) : ∑ k ∈ Finset.Icc 1 n, (if a ^ k = n then f k else 0) = 0 := by
  refine Finset.sum_eq_zero fun k hk => if_neg ?_
  have hkNe : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have : a ≤ a ^ k := Nat.le_self_pow hkNe a
  omega

private theorem finsum_eq_sum_of_covering {X : Type} [AddCommMonoid X] (n M : ℕ) (hNLeM2 : n ≤ M)
    (f : HeightOneSpectrum (𝓞 K) → ℕ → X) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ M → v ∈ s) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
      (if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) =
    ∑ v ∈ s, ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) := by
  apply finsum_eq_sum_of_support_subset
  intro v hWitness
  rw [Function.mem_support] at hWitness
  by_contra hvs
  apply hWitness
  apply sum_pow_eq_zero_of_lt
  by_contra h
  exact hvs (hs v (by omega))

open scoped Classical in
private theorem frobWeight_eq_finite_sum (σ : Gal(L/K)) (n M : ℕ) (hNLeM2 : n ≤ M)
    (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ M → v ∈ s) :
    frobeniusPrimePowerWeight σ n = ∑ v ∈ s, ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobeniusPrimes τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) := by
  unfold frobeniusPrimePowerWeight
  simp only [ite_and]
  exact finsum_eq_sum_of_covering n M hNLeM2 _ s hs

open scoped Classical in
private theorem frobenius_term_im_eq_zero_and_re_le (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (n k : ℕ) (hk : 1 ≤ k) :
    (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * frobeniusMomentSum hr σ v k else 0).im = 0 ∧
    (Nat.card Gal(L/K) : ℝ) * (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobeniusPrimes τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) ≤
      (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * frobeniusMomentSum hr σ v k else 0).re ∧
    (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * frobeniusMomentSum hr σ v k else 0).re -
      (Nat.card Gal(L/K) : ℝ) * (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobeniusPrimes τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) ≤
      (if v ∈ fullyRamifiedPrimes K L then (if Ideal.absNorm v.asIdeal ^ k = n then
        (Nat.card Gal(L/K) : ℝ) / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := by
  have hl := log_absNorm_nonneg6 v
  by_cases hWitness : v ∈ fullyRamifiedPrimes K L
  · have hc : ¬ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobeniusPrimes τ :=
      fun ⟨τ, _, hτ⟩ => not_mem_frobPrimes_of_ramified hWitness τ hτ
    obtain ⟨h1, h2, h3⟩ := frobCharSum_bounds_of_ramified hr hab σ v hk hWitness
    rw [if_pos hWitness, if_neg hc]
    split_ifs with hn
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, h1]
      refine ⟨by ring, by simpa using mul_nonneg hl h2, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h3 hl]
    · simp
  · rw [frobCharSum_eq_of_unramified hr hab σ v hk hWitness, if_neg hWitness]
    split_ifs with hn hc
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      simp only [Complex.natCast_re, Complex.natCast_im]
      refine ⟨by ring, by rw [mul_comm], by rw [mul_comm]; simp⟩
    · simp
    · simp

theorem im_charWeightedCoeff_eq_zero (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) : (characterWeightedCoeff hr σ n).im = 0 := by
  classical
  have hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ n →
      v ∈ (ChebyshevBounds.finite_primes_absNorm_le (K := K) n).toFinset :=
    fun v hWitness => (ChebyshevBounds.finite_primes_absNorm_le (K := K) n).mem_toFinset.mpr hWitness
  rw [characterWeightedCoeff_eq_finsum, finsum_eq_sum_of_covering n n le_rfl
    (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * frobeniusMomentSum hr σ v k) _ hs,
    Complex.im_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  exact (frobenius_term_im_eq_zero_and_re_le hr hab σ v n k (Finset.mem_Icc.mp hk).1).1

theorem card_mul_frobWeight_le_re (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * frobeniusPrimePowerWeight σ n ≤ (characterWeightedCoeff hr σ n).re := by
  classical
  have hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ n →
      v ∈ (ChebyshevBounds.finite_primes_absNorm_le (K := K) n).toFinset :=
    fun v hWitness => (ChebyshevBounds.finite_primes_absNorm_le (K := K) n).mem_toFinset.mpr hWitness
  rw [characterWeightedCoeff_eq_finsum, finsum_eq_sum_of_covering n n le_rfl
    (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * frobeniusMomentSum hr σ v k) _ hs,
    frobWeight_eq_finite_sum σ n n le_rfl _ hs, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  exact (frobenius_term_im_eq_zero_and_re_le hr hab σ v n k (Finset.mem_Icc.mp hk).1).2.1

theorem sum_weight_excess_le_logDisc (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, ((characterWeightedCoeff hr σ n).re - (Nat.card Gal(L/K) : ℝ) * frobeniusPrimePowerWeight σ n) ≤
      2 * logAbsDiscriminant L * Real.log x := by
  classical
  set N := ⌊x⌋₊ with hNSpec
  set g : ℝ := (Nat.card Gal(L/K) : ℝ) with hgDef
  set R' := (ramified_primes_finite (K := K) (L := L)).toFinset with hR'
  set U := (ChebyshevBounds.finite_primes_absNorm_le (K := K) N).toFinset ∪ R' with hU
  have hsU : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ N → v ∈ U :=
    fun v hWitness => Finset.mem_union_left _ ((ChebyshevBounds.finite_primes_absNorm_le (K := K) N).mem_toFinset.mpr hWitness)
  have hReLe : ∀ n ∈ Finset.Iic N, (characterWeightedCoeff hr σ n).re - g * frobeniusPrimePowerWeight σ n ≤
      ∑ v ∈ U, ∑ k ∈ Finset.Icc 1 n, (if v ∈ fullyRamifiedPrimes K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := by
    intro n hn
    have hnN : n ≤ N := Finset.mem_Iic.mp hn
    rw [characterWeightedCoeff_eq_finsum, finsum_eq_sum_of_covering n N hnN
      (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * frobeniusMomentSum hr σ v k) _ hsU,
      frobWeight_eq_finite_sum σ n N hnN _ hsU, Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    exact (frobenius_term_im_eq_zero_and_re_le hr hab σ v n k (Finset.mem_Icc.mp hk).1).2.2
  have hFilterEq : U.filter (· ∈ fullyRamifiedPrimes K L) = R' := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, Set.Finite.mem_toFinset, U, R']
    tauto
  have hg : 0 < g := by
    rw [hgDef]; exact_mod_cast Nat.card_pos
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNLeX : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hNPos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hLogNNonneg : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hLogNLeLogX2 : Real.log N ≤ Real.log x := Real.log_le_log hNPos hNLeX
  have hD : 0 ≤ logAbsDiscriminant L := logAbsDiscriminant_nonneg L
  have hHalfLeLog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcard : (R'.card : ℝ) * Real.log 2 ≤ 2 / g * logAbsDiscriminant L := by
    calc (R'.card : ℝ) * Real.log 2 = ∑ v ∈ R', Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ R', Real.log (Ideal.absNorm v.asIdeal) := by
          refine Finset.sum_le_sum fun v _ => Real.log_le_log (by norm_num) ?_
          exact_mod_cast two_le_absNorm3 v
      _ = ∑ᶠ v ∈ fullyRamifiedPrimes K L, Real.log (Ideal.absNorm v.asIdeal) :=
          (finsum_mem_eq_finite_toFinset_sum _ ramified_primes_finite).symm
      _ ≤ 2 / g * logAbsDiscriminant L := sum_log_norm_ramified_le_log_discr
  have h3 : (R'.card : ℝ) * Real.log 2 * g ≤ 2 * logAbsDiscriminant L := by
    have e : 2 / g * logAbsDiscriminant L * g = 2 * logAbsDiscriminant L := by field_simp
    calc (R'.card : ℝ) * Real.log 2 * g ≤ 2 / g * logAbsDiscriminant L * g :=
          mul_le_mul_of_nonneg_right hcard hg.le
      _ = 2 * logAbsDiscriminant L := e
  calc ∑ n ∈ Finset.Iic N, ((characterWeightedCoeff hr σ n).re - g * frobeniusPrimePowerWeight σ n)
      ≤ ∑ n ∈ Finset.Iic N, ∑ v ∈ U, ∑ k ∈ Finset.Icc 1 n, (if v ∈ fullyRamifiedPrimes K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) :=
        Finset.sum_le_sum hReLe
    _ = ∑ v ∈ U, ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n, (if v ∈ fullyRamifiedPrimes K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := Finset.sum_comm
    _ = ∑ v ∈ U, (if v ∈ fullyRamifiedPrimes K L then g / 2 * ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
        else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hWitness
        · simp only [Finset.mul_sum, mul_ite, mul_zero]
        · simp
    _ = ∑ v ∈ R', g / 2 * ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) := by
        rw [← Finset.sum_filter, hFilterEq]
    _ ≤ ∑ v ∈ R', g / 2 * Real.log N := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_pow_indicator_log_le_log _ N (two_le_absNorm3 v)
    _ = (R'.card : ℝ) * (g / 2 * Real.log N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (R'.card : ℝ) * g * Real.log N * (1 / 2) := by ring
    _ ≤ (R'.card : ℝ) * g * Real.log N * Real.log 2 :=
        mul_le_mul_of_nonneg_left hHalfLeLog2 (by positivity)
    _ = ((R'.card : ℝ) * Real.log 2 * g) * Real.log N := by ring
    _ ≤ (2 * logAbsDiscriminant L) * Real.log N := mul_le_mul_of_nonneg_right h3 hLogNNonneg
    _ ≤ 2 * logAbsDiscriminant L * Real.log x := mul_le_mul_of_nonneg_left hLogNLeLogX2 (by positivity)

end

end Chebotarev
end Deduction2
