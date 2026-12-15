/- Reading edition
Expands each local Euler factor of a Hecke L-series as a logarithmic Dirichlet series,
then shows the L-series times an entire nonvanishing factor equals the exponential of its
log series restricted to integers coprime to a finite prime set.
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
    refine Finset.sum_eq_zero fun v hWitness ↦ ?_
    obtain ⟨ℓ, hEllDvd, hEvalAux5⟩ := (hP v).1 hWitness
    rw [localLogCoeff, Finset.sum_eq_zero, zero_div]
    intro k hk
    rw [ite_eq_right_iff]
    intro hk'
    have hkLower := (Finset.mem_Icc.1 hk).1
    exact absurd (hk' ▸ dvd_pow hEvalAux5 (by omega)) (H ℓ hEllDvd)
  · push Not at H
    obtain ⟨ℓ, hEllDvd, hEllSpec2⟩ := H
    rw [HeckeCharacter.twistedMangoldt, finsum_eq_sum_of_support_subset _ (s := P) ?_, Finset.sum_div]
    · rfl
    intro v hWitness
    rw [Function.mem_support] at hWitness
    obtain ⟨k, hk, hTermNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hWitness
    have hNormPowEqN : Ideal.absNorm v.asIdeal ^ k = n := by
      by_contra h
      exact hTermNeZero (by simp [h])
    rw [Finset.mem_coe, hP]
    obtain ⟨p, f, hp, hf, hpf⟩ := ChebyshevBounds.absNorm_eq_prime_pow2 v
    have h1 : ℓ ∣ (p ^ f) ^ k := by rw [← hpf, hNormPowEqN]; exact hEllSpec2
    have hEllEq : ℓ = p :=
      (Nat.prime_dvd_prime_iff_eq (hT ℓ hEllDvd) hp).1
        ((hT ℓ hEllDvd).dvd_of_dvd_pow ((hT ℓ hEllDvd).dvd_of_dvd_pow h1))
    refine ⟨ℓ, hEllDvd, ?_⟩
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
    rintro v ⟨ℓ, hEllDvd, hEvalAux5⟩
    simp only [Set.mem_iUnion]
    refine ⟨ℓ, hEllDvd, ?_⟩
    show v.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    obtain ⟨p, f, hp, hf, hpf⟩ := ChebyshevBounds.absNorm_eq_prime_pow2 v
    have hEllEq : ℓ = p := (Nat.prime_dvd_prime_iff_eq (hT ℓ hEllDvd) hp).1
      ((hT ℓ hEllDvd).dvd_of_dvd_pow (hpf ▸ hEvalAux5))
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
    have hSeriesEstimate := lseriesSummable_mangoldt_div_log c s hs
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
      have := hSeriesEstimate.sub hrS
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
