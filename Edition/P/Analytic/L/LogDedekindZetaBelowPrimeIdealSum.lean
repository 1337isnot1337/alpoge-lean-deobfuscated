/- Reading edition
Shows that for real s > 1 the Dedekind zeta value is real and positive and its logarithm
is at most the prime ideal zeta sum plus a constant, using summability of nonprime von
Mangoldt terms.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.P.PrimeIdealNormBounds
import P.Analytic.P.PrimeIdealCountMangoldtSplit
import P.Analytic.N.NumberFieldMangoldtBounds
import P.Analytic.H.HeckeLSeriesEulerLogarithm
import P.Analytic.P.PrimeIdealZetaSummability

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

open IsDedekindDomain ChebyshevBounds

private noncomputable def higherPrimePowerWeight2 {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ k ∈ Finset.Ioc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private lemma prime_power_sum_eq_first_add_higher {K : Type*} [Field K] [NumberField K] (n : ℕ) (hn : 1 ≤ n)
    (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if Ideal.absNorm v.asIdeal = n then Real.log n else 0) + higherPrimePowerWeight2 n v := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons, pow_one]
  unfold higherPrimePowerWeight2
  congr 1
  split_ifs with h
  · rw [h]
  · rfl

private lemma von_mangoldt_eq_sum_prime_powers {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    numberFieldMangoldt K n = ∑ v ∈ (finite_primes_absNorm_le (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold numberFieldMangoldt
  apply finsum_eq_sum_of_support_subset
  intro v hvSupport
  rw [Function.mem_support] at hvSupport
  obtain ⟨k, hk, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvSupport
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at hNonzero with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · exact absurd rfl hNonzero

private lemma prime_count_eq_card_filter_of_le {K : Type*} [Field K] [NumberField K] (n : ℕ) (B : ℕ)
    (hB : n ≤ B) :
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

private lemma von_mangoldt_eq_prime_count_mul_log_add {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    numberFieldMangoldt K n = primeNormCount K n * Real.log n +
      ∑ v ∈ (finite_primes_absNorm_le (K := K) n).toFinset, higherPrimePowerWeight2 n v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold numberFieldMangoldt higherPrimePowerWeight2
    simp
  rw [von_mangoldt_eq_sum_prime_powers, Finset.sum_congr rfl (fun v _ => prime_power_sum_eq_first_add_higher n hn v),
    Finset.sum_add_distrib, prime_count_eq_card_filter_of_le n n le_rfl]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma mangoldt_prime_eq_count_mul_log {K : Type*} [Field K] [NumberField K] (p : ℕ)
    (hp : p.Prime) : numberFieldMangoldt K p = primeNormCount K p * Real.log p := by
  rw [von_mangoldt_eq_prime_count_mul_log_add p]
  have : ∀ v : HeightOneSpectrum (𝓞 K), higherPrimePowerWeight2 p v = 0 := by
    intro v
    unfold higherPrimePowerWeight2
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    split_ifs with h
    · have := Nat.Prime.eq_one_of_pow (h ▸ hp)
      omega
    · rfl
  simp [this]

private lemma vonMangoldt_div_log_le_one (n : ℕ) :
    ArithmeticFunction.vonMangoldt n / Real.log n ≤ 1 := by
  rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  · exact (div_le_one h).mpr ArithmeticFunction.vonMangoldt_le_log

private lemma summable_nonprime_mangoldt_terms :
    Summable (fun n : ℕ => if n.Prime then (0 : ℝ) else
      ArithmeticFunction.vonMangoldt n / Real.log n / n) := by
  set g : ℕ → ℝ := fun n => if n.Prime then (0 : ℝ) else
      ArithmeticFunction.vonMangoldt n / Real.log n / n with hg
  have g_nonneg : ∀ n, 0 ≤ g n := by
    intro n
    simp only [hg]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.log_natCast_nonneg n)) (Nat.cast_nonneg n)
  have hGLe : ∀ n, g n ≤ 1 / (n : ℝ) := by
    intro n
    simp only [hg]
    split_ifs
    · exact one_div_nonneg.mpr (Nat.cast_nonneg n)
    · exact div_le_div_of_nonneg_right (vonMangoldt_div_log_le_one n) (Nat.cast_nonneg n)
  let φ : Nat.Primes × ℕ → ℕ := fun x => (x.1 : ℕ) ^ (x.2 + 2)
  have hinj : Function.Injective φ := by
    rintro ⟨p, j⟩ ⟨q, i⟩ h
    simp only [φ] at h
    have hpq : (p : ℕ) = q := by
      have h1 : (p : ℕ) ∣ (q : ℕ) ^ (i + 2) := h ▸ dvd_pow_self _ (by omega)
      exact (Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp (p.prop.dvd_of_dvd_pow h1)
    rw [hpq] at h
    have hji : j + 2 = i + 2 := Nat.pow_right_injective q.prop.two_le h
    have hpq' : p = q := Nat.Primes.coe_nat_injective hpq
    rw [hpq', show j = i by omega]
  have hsupp : ∀ n ∉ Set.range φ, g n = 0 := by
    intro n hn
    simp only [hg]
    split_ifs with hp
    · rfl
    · by_contra hNonzero
      have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by
        intro h0
        apply hNonzero
        rw [h0, zero_div, zero_div]
      rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
      obtain ⟨p, k, hp', hk, rfl⟩ := hΛ
      have hkNeOne : k ≠ 1 := by
        rintro rfl
        exact hp (by simpa using hp')
      exact hn ⟨(⟨p, hp'⟩, k - 2), by simp only [φ]; congr 1; omega⟩
  rw [← hinj.summable_iff hsupp]
  have hk : Summable (fun x : Nat.Primes × ℕ => (((x.1 : ℕ) : ℝ) ^ 2)⁻¹ *
      (((x.1 : ℕ) : ℝ)⁻¹) ^ x.2) := by
    have hpos : ∀ p : Nat.Primes, (2 : ℝ) ≤ ((p : ℕ) : ℝ) := fun p => by
      exact_mod_cast p.prop.two_le
    have hr0 : ∀ p : Nat.Primes, 0 ≤ (((p : ℕ) : ℝ))⁻¹ := fun p => inv_nonneg.mpr (Nat.cast_nonneg _)
    have hr1 : ∀ p : Nat.Primes, (((p : ℕ) : ℝ))⁻¹ < 1 := fun p =>
      inv_lt_one_of_one_lt₀ (by linarith [hpos p])
    rw [summable_prod_of_nonneg (fun x => by
      exact mul_nonneg (inv_nonneg.mpr (by positivity)) (pow_nonneg (hr0 x.1) _))]
    refine ⟨fun p => ?_, ?_⟩
    · simp only
      exact (summable_geometric_of_lt_one (hr0 p) (hr1 p)).mul_left ((((p : ℕ) : ℝ) ^ 2)⁻¹)
    have hSummable : Summable (fun p : Nat.Primes => 2 * ((((p : ℕ) : ℝ)) ^ 2)⁻¹) :=
      ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective
        Nat.Primes.coe_nat_injective).mul_left 2
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hSummable
    · exact tsum_nonneg fun j =>
        mul_nonneg (inv_nonneg.mpr (by positivity)) (pow_nonneg (hr0 p) _)
    · simp only
      rw [tsum_mul_left, tsum_geometric_of_lt_one (hr0 p) (hr1 p), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (by positivity))
      have h2 : (((p : ℕ) : ℝ))⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (hpos p)
      refine inv_le_of_inv_le₀ (by norm_num) ?_
      linarith
  refine Summable.of_nonneg_of_le (fun x => g_nonneg _) (fun x => ?_) hk
  refine (hGLe _).trans (le_of_eq ?_)
  simp only [φ]
  push_cast
  rw [one_div, pow_add, mul_inv, inv_pow, mul_comm]

theorem log_dedekindZeta_le_primeIdealZetaSum (M : Type*) [Field M] [NumberField M] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s → 0 < (dedekindZeta M s).re ∧ (dedekindZeta M s).im = 0 ∧
      Real.log (dedekindZeta M s).re ≤
        (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 M))).primeIdealZetaSum s + C := by
  set D : ℝ := (Module.finrank ℚ M : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  set g : ℕ → ℝ := fun n => if n.Prime then (0 : ℝ) else
      ArithmeticFunction.vonMangoldt n / Real.log n / n with hg
  have hgs : Summable g := summable_nonprime_mangoldt_terms
  refine ⟨D * ∑' n, g n, fun s hs => ?_⟩
  have hs0 : 0 < s := by linarith
  set b : ℕ → ℝ := fun n => numberFieldMangoldt M n / Real.log n / (n : ℝ) ^ s with hb
  have hE : LSeries (fun n ↦ (numberFieldMangoldt M n : ℂ) / (Real.log n : ℂ)) (s : ℂ) =
      ((∑' n, b n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1
    ext n
    rw [LSeries.term]
    split_ifs with h
    · simp [hb, h]
    · simp only [hb, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) n),
        Complex.ofReal_natCast]
  have hz : dedekindZeta M s = ((Real.exp (∑' n, b n) : ℝ) : ℂ) := by
    rw [ChebyshevBounds.dedekindZeta_eq_exp_series (by simpa using hs), hE, Complex.ofReal_exp]
  rw [hz, Complex.ofReal_re, Complex.ofReal_im, Real.log_exp]
  refine ⟨Real.exp_pos _, rfl, ?_⟩
  have hc := hasSum_primeIdealZeta_by_norm (K := M) Set.univ hs
  set c : ℕ → ℝ := fun n : ℕ => (({v ∈ (Set.univ : Set (HeightOneSpectrum (𝓞 M))) |
    Ideal.absNorm v.asIdeal = n}.ncard : ℝ) * (n : ℝ) ^ (-s)) with hcEq
  have hbs : Summable b := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      ((Real.summable_nat_rpow_inv.mpr hs).mul_left D)
    · exact div_nonneg (div_nonneg (numberFieldMangoldt_nonneg n) (Real.log_natCast_nonneg n))
        (Real.rpow_nonneg (Nat.cast_nonneg n) s)
    · simp only [hb]
      rw [div_eq_mul_inv _ ((n : ℝ) ^ s)]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s))
      rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h | h
      · rw [← h, div_zero]
        exact hD0
      · rw [div_le_iff₀ h]
        calc numberFieldMangoldt M n ≤ D * ArithmeticFunction.vonMangoldt n := numberFieldMangoldt_le_degree_mul n
          _ ≤ D * Real.log n := mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hD0
  set e : ℕ → ℝ := fun n => b n - c n with he
  have hSummableE : Summable e := hbs.sub hc.summable
  have hHasSum : HasSum b ((Set.univ : Set (HeightOneSpectrum (𝓞 M))).primeIdealZetaSum s +
      ∑' n, e n) := by
    have := hc.add hSummableE.hasSum
    convert this using 1
    ext n
    simp only [he]
    ring
  rw [hHasSum.tsum_eq]
  suffices key : ∑' n, e n ≤ D * ∑' n, g n by linarith
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_) hSummableE (hgs.mul_left D)
  by_cases hp : n.Prime
  · have h0 : e n = 0 := by
      simp only [he, hb, hcEq]
      rw [mangoldt_prime_eq_count_mul_log n hp, Set.sep_univ]
      have hl : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      rw [mul_div_cancel_right₀ _ hl, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      unfold primeNormCount
      ring
    rw [h0]
    simp only [hg, hp, ↓reduceIte, mul_zero]
    exact le_rfl
  · have hc0 : 0 ≤ c n :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have h1 : b n ≤ D * g n := by
      simp only [hb, hg, hp, ↓reduceIte]
      have hx : numberFieldMangoldt M n / Real.log n ≤
          D * (ArithmeticFunction.vonMangoldt n / Real.log n) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (numberFieldMangoldt_le_degree_mul n) (Real.log_natCast_nonneg n)
      have hx0 : 0 ≤ numberFieldMangoldt M n / Real.log n :=
        div_nonneg (numberFieldMangoldt_nonneg n) (Real.log_natCast_nonneg n)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hns : (n : ℝ) ≤ (n : ℝ) ^ s := by
          calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 hs.le
        calc numberFieldMangoldt M n / Real.log   n / (n : ℝ) ^ s ≤ numberFieldMangoldt M n / Real.log n / n :=
              div_le_div_of_nonneg_left hx0 (by linarith) hns
          _ ≤ D * (ArithmeticFunction.vonMangoldt n / Real.log n) / n :=
              div_le_div_of_nonneg_right hx (by linarith)
          _ = _ := by ring
    simp only [he]
    linarith

end ResidueRing

end RayNormReciprocity

end Deduction2
