/- Reading edition
P.M03360 · How does multiplying a Hecke L-series by finitely many Euler factors filter its log series?

project-zeros · `Deduction2.ZetaDivisibility` (`v648205.w538264`, source line 8).
Uses `HeckeCharacter.twistedMangoldt` (`v471415`, `P.M58045`), `twistedMangoldt_summable`
(`w315403`) and `lSeries_eq_exp_log_series` (`w619656`, `P.M64436`), and
`ChebyshevBounds.absNorm_eq_prime_pow2` (`v481545.w732175`, `P.M85065`).

Main theorem: `exists_entire_factor_removing_primes` (`w454555`, source lines 159–219).
For any `c : HeckeCharacter K` and finite set `T : Finset ℕ` of primes (`hT : ∀ ℓ ∈ T, ℓ.Prime`),
produces an entire function `A : ℂ → ℂ` (depending only on `c` and `T`, independent of `s`) with
`A s ≠ 0` for all `0 < s.re` and, for all `1 < s.re`,
  A s * c.lSeries s =
    exp (LSeries (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.twistedMangoldt n / (Real.log n : ℂ) else 0) s).
Here `hT` rules out `0 ∈ T` and identifies `ℓ = p` whenever `ℓ ∣ p ^ f`. The coefficients at
`n = 0` and `n = 1` vanish (`Finset.Icc 1 0 = ∅`, `Ideal.absNorm v.asIdeal ≥ 2`, and `Real.log 0 =
Real.log 1 = 0`, using `x / 0 = 0` in `ℂ`). On `s.re ≤ 0`, `A` may vanish (e.g. at `s = 0` when
`c.toFun v.asIdeal = 1`); primes with `c.toFun v.asIdeal = 0` contribute trivial factor `1`.

1. Local log series at one prime `v` (16–104; write `c(v) := c.toFun v.asIdeal` and
   `N(v) := Ideal.absNorm v.asIdeal`).
   Defines `localLogCoeff c v n` (`w167803`, 16–18) summing `c(v)^k * log N(v)` over `k ∈ [1, n]`
   with `N(v)^k = n`, divided by `log n`. Shows `2 ≤ N(v)` (`two_le_abs_norm4`, `w411799`, 20–23),
   hence `‖c(v) * N(v)^(-s)‖ ≤ N(v)^(-s.re) < 1` (`norm_local_euler_term_lt_one`, `w983972`,
   25–34, via `c.norm_le_one`) and `1 - c(v) * N(v)^(-s) ≠ 0` (`one_sub_local_term_ne_zero`,
   `w880480`, 36–41) for `0 < s.re`. At `n = N(v)^k`, `LSeries.term (localLogCoeff c v) s n`
   equals `(c(v) * N(v)^(-s))^k / k` (`lseries_term_localLogCoeff_prime_pow`, `w907606`, 43–78;
   for `k = 0` both sides are `0`), and vanishes off `range (N(v)^·)`. `Complex.hasSum_taylorSeries_neg_log`
   yields `LSeriesSummable` and `LSeries (localLogCoeff c v) s = -log (1 - c(v) * N(v)^(-s))`
   (`localLogCoeff_lseries_eq_neg_log`, `w867526`, 80–104).
2. Excluded-coefficient identity (`excluded_coeff_eq_sum_local`, `w303401`, 106–139).
   If `P` is the finset of all primes `v` of `𝓞 K` with `∃ ℓ ∈ T, ℓ ∣ N(v)`, then for every `n`,
   the removed coefficient equals `∑ v ∈ P, localLogCoeff c v n` (both vanish if `n` avoids `T`,
   and if `ℓ ∣ n = N(v)^k = p^(f * k)` then `ℓ = p ∣ N(v)`, so `v ∈ P`).
3. Global summability (`lseriesSummable_mangoldt_div_log`, `w222989`, 141–157).
   For `1 < s.re` and `n ≥ 2`, use `‖c.twistedMangoldt n / log n‖ ≤ ‖c.twistedMangoldt n‖ / log 2`
   to compare series terms. Both initial terms vanish.
4. Euler-factor assembly (159–219).
   `P` is finite by `Ideal.finite_factors` on `Ideal.span {(ℓ : 𝓞 K)}` for `ℓ ∈ T` (165–183). Sets
   `A s := ∏ v ∈ P, (1 - c(v) * N(v)^(-s))` (184), entire and nonzero on `0 < s.re` (186–193). For
   `1 < s.re`, subtracts `∑ v ∈ P, localLogCoeff c v` from the full log series via `LSeries_add`
   and `LSeries_sum`, exponentiates, and cancels each local factor (194–219).

Small-case check: for `T = ∅`, `P = ∅` and `A s = 1` identically. For `K = ℚ`, trivial `c`, and
`T = {2}`, `A s = 1 - 2 ^ (-s)` (nonzero at `s = 2`, vanishing at `s = 0`), and `localLogCoeff` is
`1 / k` at `n = 2 ^ k` (`k ≥ 1`) and `0` elsewhere.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.H.HeckeLSeriesEulerLogarithm
import P.Analytic.P.PrimeIdealNormBounds

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex IsDedekindDomain

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private def localLogCoeff (c : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) : ℂ :=
  (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
      c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) / (Real.log n : ℂ)

private theorem two_le_abs_norm4 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, hpf⟩ := ChebyshevBounds.absNorm_eq_prime_pow2 v
  rw [hpf]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private theorem norm_local_euler_term_lt_one (c : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : ‖c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have hq := two_le_abs_norm4 v
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))
      (by linarith)
  calc _ ≤ 1 * ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (c.norm_le_one _) (by positivity)
    _ < 1 := by rw [one_mul]; exact h1

private theorem one_sub_local_term_ne_zero (c : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : 1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have := norm_local_euler_term_lt_one c v s hs
  rw [← sub_eq_zero.mp h, norm_one] at this
  exact lt_irrefl _ this

private theorem lseries_term_localLogCoeff_prime_pow (c : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) (k : ℕ) :
    LSeries.term (localLogCoeff c v) s (Ideal.absNorm v.asIdeal ^ k) =
      (c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k / k := by
  have hq := two_le_abs_norm4 v
  rw [LSeries.term_def₀ (by simp [localLogCoeff])]
  rcases k with _ | m
  · simp [localLogCoeff]
  · have hsum : (∑ j ∈ Finset.Icc 1 (Ideal.absNorm v.asIdeal ^ (m + 1)),
        if Ideal.absNorm v.asIdeal ^ j = Ideal.absNorm v.asIdeal ^ (m + 1) then
          c.toFun v.asIdeal ^ j * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
        c.toFun v.asIdeal ^ (m + 1) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) := by
      rw [Finset.sum_eq_single (m + 1)]
      · simp
      · intro b _ hb
        rw [ite_eq_right_iff]
        intro h
        exact absurd (Nat.pow_right_injective hq h) hb
      · intro h
        exfalso
        apply h
        rw [Finset.mem_Icc]
        exact ⟨by omega, (Nat.lt_pow_self (by omega)).le⟩
    have hLogNormPowEq : (Real.log ((Ideal.absNorm v.asIdeal ^ (m + 1) : ℕ) : ℝ) : ℂ) =
        ((m : ℂ) + 1) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    have hlq : (Real.log (Ideal.absNorm v.asIdeal) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact (Real.log_pos (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))).ne'
    have hcp : ((Ideal.absNorm v.asIdeal ^ (m + 1) : ℕ) : ℂ) ^ (-s) =
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (m + 1) := by
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    rw [localLogCoeff, hsum, hLogNormPowEq, hcp, mul_pow, Nat.cast_succ]
    have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp

private theorem localLogCoeff_lseries_eq_neg_log (c : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : LSeriesSummable (localLogCoeff c v) s ∧
      LSeries (localLogCoeff c v) s =
        -Complex.log (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  have hq := two_le_abs_norm4 v
  have hinj : Function.Injective (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k) :=
    Nat.pow_right_injective hq
  have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k),
      LSeries.term (localLogCoeff c v) s n = 0 := by
    intro n hn
    rw [LSeries.term_def₀ (by simp [localLogCoeff]), localLogCoeff, Finset.sum_eq_zero, zero_div, zero_mul]
    intro j _
    rw [ite_eq_right_iff]
    intro h
    exact absurd ⟨j, h⟩ hn
  have hcomp : (LSeries.term (localLogCoeff c v) s) ∘ (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k) =
      fun k : ℕ ↦ (c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k / k :=
    funext (lseries_term_localLogCoeff_prime_pow c v s)
  have hz := Complex.hasSum_taylorSeries_neg_log (norm_local_euler_term_lt_one c v s hs)
  rw [← hcomp] at hz
  refine ⟨(hinj.summable_iff hsupp).mp hz.summable, ?_⟩
  rw [LSeries, ← hinj.tsum_eq (fun n hn ↦ ?_)]
  · exact hz.tsum_eq
  · by_contra h
    exact hn (hsupp n h)

private theorem excluded_coeff_eq_sum_local (c : HeckeCharacter K) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime)
    (P : Finset (HeightOneSpectrum (𝓞 K)))
    (hP : ∀ v, v ∈ P ↔ ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal) (n : ℕ) :
    (if ∀ ℓ ∈ T, ¬ ℓ ∣ n then 0 else c.twistedMangoldt n / (Real.log n : ℂ)) =
      ∑ v ∈ P, localLogCoeff c v n := by
  split_ifs with H
  · symm
    refine Finset.sum_eq_zero fun v hvMemP ↦ ?_
    obtain ⟨ℓ, hEllMemT, hEllDvdNorm⟩ := (hP v).1 hvMemP
    rw [localLogCoeff, Finset.sum_eq_zero, zero_div]
    intro k hk
    rw [ite_eq_right_iff]
    intro hk'
    have hkLower := (Finset.mem_Icc.1 hk).1
    exact absurd (hk' ▸ dvd_pow hEllDvdNorm (by omega)) (H ℓ hEllMemT)
  · push Not at H
    obtain ⟨ℓ, hEllMemT, hEllDvdN⟩ := H
    rw [HeckeCharacter.twistedMangoldt, finsum_eq_sum_of_support_subset _ (s := P) ?_, Finset.sum_div]
    · rfl
    intro v hvInSupport
    rw [Function.mem_support] at hvInSupport
    obtain ⟨k, hk, hTermNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvInSupport
    have hNormPowEqN : Ideal.absNorm v.asIdeal ^ k = n := by
      by_contra h
      exact hTermNeZero (by simp [h])
    rw [Finset.mem_coe, hP]
    obtain ⟨p, f, hp, hf, hpf⟩ := ChebyshevBounds.absNorm_eq_prime_pow2 v
    have h1 : ℓ ∣ (p ^ f) ^ k := by rw [← hpf, hNormPowEqN]; exact hEllDvdN
    have hEllEq : ℓ = p :=
      (Nat.prime_dvd_prime_iff_eq (hT ℓ hEllMemT) hp).1
        ((hT ℓ hEllMemT).dvd_of_dvd_pow ((hT ℓ hEllMemT).dvd_of_dvd_pow h1))
    refine ⟨ℓ, hEllMemT, ?_⟩
    rw [hpf, hEllEq]
    exact dvd_pow_self p hf.ne'

private theorem lseriesSummable_mangoldt_div_log (c : HeckeCharacter K) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ c.twistedMangoldt n / (Real.log n : ℂ)) s := by
  have hΛ : Summable fun n ↦ ‖LSeries.term c.twistedMangoldt s n‖ :=
    summable_norm_iff.mpr (c.twistedMangoldt_summable hs)
  show Summable (LSeries.term _ s)
  refine Summable.of_norm_bounded (hΛ.div_const (Real.log 2)) fun n ↦ ?_
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [LSeries.term]
    all_goals positivity
  · have hnNeZero : n ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero hnNeZero, LSeries.term_of_ne_zero hnNeZero]
    have hLogNPos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hLogTwoLeLogN : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [show c.twistedMangoldt n        / (Real.log n : ℂ) / (n : ℂ) ^ s =
      (c.twistedMangoldt n / (n         : ℂ) ^ s) * ((Real.log n : ℝ) : ℂ)⁻¹ by ring]
    rw [norm_mul, norm_inv,     Complex.norm_real, Real.norm_of_nonneg hLogNPos.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.log_pos (by norm_num)) hLogTwoLeLogN) (norm_nonneg _)

theorem exists_entire_factor_removing_primes (c : HeckeCharacter K) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ (∀ s : ℂ, 0 < s.re → A s ≠ 0) ∧
      ∀ s : ℂ, 1 < s.re → A s * c.lSeries s =
        exp (LSeries (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.twistedMangoldt n / (Real.log n : ℂ) else 0)
          s) := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 K) | ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal}.Finite := by
    refine Set.Finite.subset (T.finite_toSet.biUnion
      (t := fun ℓ ↦ {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)}})
      fun ℓ hℓ ↦ Ideal.finite_factors (by simp [(hT ℓ hℓ).ne_zero])) ?_
    rintro v ⟨ℓ, hEllMemT, hEllDvdNorm⟩
    simp only [Set.mem_iUnion]
    refine ⟨ℓ, hEllMemT, ?_⟩
    show v.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    obtain ⟨p, f, hp, hf, hpf⟩ := ChebyshevBounds.absNorm_eq_prime_pow2 v
    have hEllEq : ℓ = p := (Nat.prime_dvd_prime_iff_eq (hT ℓ hEllMemT) hp).1
      ((hT ℓ hEllMemT).dvd_of_dvd_pow (hpf ▸ hEllDvdNorm))
    have hmem := Ideal.absNorm_mem v.asIdeal
    rw [hpf, Nat.cast_pow] at hmem
    rw [hEllEq]
    exact v.isPrime.mem_of_pow_mem f hmem
  set P := hfin.toFinset with hPEq
  have hP : ∀ v, v ∈ P ↔ ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal := fun v ↦ by
    rw [hPEq, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨fun s ↦ ∏ v ∈ P, (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)),
    ?_, ?_, ?_⟩
  · refine Differentiable.fun_finsetProd fun v _ ↦ ?_
    have hNormCastNeZero : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
      have := two_le_abs_norm4 v
      exact_mod_cast (by omega : Ideal.absNorm v.asIdeal ≠ 0)
    exact (differentiable_const _).sub
      ((differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl hNormCastNeZero)))
  · intro s hs
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ one_sub_local_term_ne_zero c v s hs
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [c.lSeries_eq_exp_log_series hs]
    have hFullSeriesSummable := lseriesSummable_mangoldt_div_log c s hs
    have hLSeriesSummable : ∀ v ∈ P, LSeriesSummable (localLogCoeff c v) s :=
      fun v _ ↦ (localLogCoeff_lseries_eq_neg_log c v s hs0).1
    have hrS : LSeriesSummable (∑ v ∈ P, localLogCoeff c v) s := LSeriesSummable.sum hLSeriesSummable
    have hfg : (fun n ↦ c.twistedMangoldt n / (Real.log n : ℂ)) =
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.twistedMangoldt n / (Real.log n : ℂ) else 0) +
          ∑ v ∈ P, localLogCoeff c v := by
      funext n
      rw [Pi.add_apply, Finset.sum_apply, ← excluded_coeff_eq_sum_local c T hT P hP n]
      split_ifs <;> simp
    have hFilteredSeriesSummable : LSeriesSummable
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.twistedMangoldt n / (Real.log n : ℂ) else 0) s := by
      have := hFullSeriesSummable.sub hrS
      rw [hfg, add_sub_cancel_right] at this
      exact this
    rw [hfg, LSeries_add hFilteredSeriesSummable hrS, LSeries_sum hLSeriesSummable, Complex.exp_add, Complex.exp_sum]
    have hloc : ∀ v ∈ P, exp (LSeries (localLogCoeff c v) s) =
        (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
      intro v _
      rw [(localLogCoeff_lseries_eq_neg_log c v s hs0).2, Complex.exp_neg, Complex.exp_log
        (one_sub_local_term_ne_zero c v s hs0)]
    rw [Finset.prod_congr rfl hloc, mul_left_comm, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun v _ ↦ mul_inv_cancel₀ (one_sub_local_term_ne_zero c v s hs0), mul_one]

end

end Deduction2.ZetaDivisibility
