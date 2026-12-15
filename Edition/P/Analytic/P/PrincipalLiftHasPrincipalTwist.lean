/- Reading edition
Finds a finite set of rational primes covering ramification and the lifted modulus, then
shows a principal base-changed character forces some twist by a realized Galois character
to be principal.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.T.TrivialHeckeCharacterAndCoefficients
import P.Analytic.H.HeckeLSeriesEulerLogarithm
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RamifiedPrimesFiniteness
import P.Analytic.E.EntireContinuationOfHeckeLSeries
import P.Analytic.R.RemovingFinitelyManyEulerFactors
import P.Analytic.T.TwistedMangoldtDecompositionInLift

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex Filter Topology

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

private theorem exists_prime_factor_mem_of_nat_cast_mem {S : Type} [CommRing S] (P : Ideal S) (hP : P.IsPrime) :
    ∀ a : ℕ, a ≠ 0 → (a : S) ∈ P → ∃ ℓ ∈ a.primeFactors, (ℓ : S) ∈ P := by
  refine Nat.recOnMul (motive := fun a => a ≠ 0 → (a : S) ∈ P → ∃ ℓ ∈ a.primeFactors, (ℓ : S) ∈ P)
    ?_ ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro _ h
    rw [Nat.cast_one] at h
    exact absurd ((Ideal.eq_top_iff_one P).mpr h) hP.ne_top
  · intro p hp _ h
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, dvd_rfl, hp.ne_zero⟩, h⟩
  · intro a b ha hb hab h
    rw [Nat.cast_mul] at h
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
    have hbNe : b ≠ 0 := right_ne_zero_of_mul hab
    rcases hP.mem_or_mem h with h | h
    · obtain ⟨ℓ, hℓ, hPrimeFactorProp⟩ := ha ha0 h
      exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_right a b) hab hℓ, hPrimeFactorProp⟩
    · obtain ⟨ℓ, hℓ, hPrimeFactorProp⟩ := hb hbNe h
      exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_left b a) hab hℓ, hPrimeFactorProp⟩

private theorem prime_dvd_of_both_mem {S : Type} [CommRing S] (P : Ideal S) (hP : P.IsPrime) (ℓ a : ℕ)
    (hℓ : ℓ.Prime) (hPrimeFactorProp : (ℓ : S) ∈ P) (hAMem12 : (a : S) ∈ P) : ℓ ∣ a := by
  by_contra h
  have hc : IsCoprime (ℓ : ℤ) (a : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hℓ.coprime_iff_not_dvd).mpr h)
  obtain ⟨u, v, huv⟩ := hc.map (Int.castRingHom S)
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.add_mem (P.mul_mem_left _ hPrimeFactorProp) (P.mul_mem_left _ hAMem12)

private theorem exists_prime_set_covering_ramification {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [IsGalois K K'] (c' : HeckeCharacter K') :
    ∃ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → RayNormReciprocity.isRamifiedPrime K K' p → ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p) ∧
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K'),
        (∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal) → IsCoprime v.asIdeal c'.modulus) := by
  obtain ⟨R, hR⟩ := RayNormReciprocity.NormIndex.exists_finset_ramified_primes (K := K) (M := K')
  have hNormNe : ∀ p ∈ R, Ideal.absNorm p ≠ 0 := fun p hp => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ring.ne_bot_of_isMaximal_of_not_isField ((hR p).1 hp).1 (RingOfIntegers.not_isField K)
  have hm0 : Ideal.absNorm c'.modulus ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact c'.mapBot
  have hProdNe : Ideal.absNorm c'.modulus * ∏ p ∈ R, Ideal.absNorm p ≠ 0 :=
    mul_ne_zero hm0 (Finset.prod_ne_zero_iff.mpr hNormNe)
  refine ⟨(Ideal.absNorm c'.modulus * ∏ p ∈ R, Ideal.absNorm p).primeFactors,
    fun ℓ hℓ => (Nat.mem_primeFactors.mp hℓ).1, ?_, ?_⟩
  · intro p hp hpProp
    have hpR : p ∈ R := (hR p).2 ⟨hp, hpProp⟩
    obtain ⟨ℓ, hℓ, hPrimeFactor⟩ :=
      exists_prime_factor_mem_of_nat_cast_mem p hp.isPrime _ (hNormNe p hpR) (Ideal.absNorm_mem p)
    exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpR) _) hProdNe hℓ,
      hPrimeFactor⟩
  · intro v hvMem
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hNonzero
    have hle : c'.modulus ≤ v.asIdeal :=
      calc c'.modulus ≤ v.asIdeal ⊔ c'.modulus := le_sup_right
        _ = v.asIdeal := (v.isMaximal.eq_of_le hNonzero le_sup_left).symm
    have hNormNe2 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    obtain ⟨ℓ, hℓ, hEllMem⟩ := exists_prime_factor_mem_of_nat_cast_mem v.asIdeal v.isPrime _ hNormNe2 (Ideal.absNorm_mem _)
    have hPrimeFactor := Nat.mem_primeFactors.mp hℓ
    have hdvd : ℓ ∣ Ideal.absNorm c'.modulus :=
      prime_dvd_of_both_mem v.asIdeal v.isPrime ℓ _ hPrimeFactor.1 hEllMem (hle (Ideal.absNorm_mem _))
    exact hvMem ℓ (Nat.mem_primeFactors.mpr ⟨hPrimeFactor.1, dvd_mul_of_dvd_left hdvd _, hProdNe⟩) hPrimeFactor.2.1

theorem exists_principal_twist_of_lift_principal (hr : galoisCharacterRealization) (hhk : heckeAnalyticContinuation)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : HeckeCharacter K) (c' : HeckeCharacter K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → HeckeCharacter K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (Chebotarev.realizingHeckeCharacter hr χ).toFun I)
    (hp : c'.isPrincipal2) :
    ∃ χ : Gal(K'/K) →* ℂˣ, (d χ).isPrincipal2 := by
  classical
  by_contra hNonzero
  push Not at hNonzero
  obtain ⟨T, hTSpec, hTCondition, hTEstimate2⟩ := exists_prime_set_covering_ramification (K := K) c'
  have hΛ : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) →
      (HeckeCharacter.trivialValue K').twistedMangoldt n = ∑ χ ∈ Chebotarev.galoisCharacters K K', (d χ).twistedMangoldt n := by
    intro n hn
    rw [← mangoldt_lift_eq_sum_twists hr hab c c' hc' d hd T hTCondition n hn]
    unfold HeckeCharacter.twistedMangoldt
    refine finsum_congr fun v => Finset.sum_congr rfl fun k hk => ?_
    split_ifs with h
    · have hkNe : k ≠ 0 := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      have hcop : IsCoprime v.asIdeal c'.modulus :=
        hTEstimate2 v fun ℓ hℓ hEllDvd => hn ℓ hℓ (by rw [← h]; exact dvd_pow hEllDvd hkNe)
      rw [hp v.asIdeal v.ne_bot hcop]
      rfl
    · rfl
  choose f hfd hfeq using fun χ : Gal(K'/K) →* ℂˣ => exists_entire_pole_removed_lSeries hhk (d χ)
  choose A hDiff9 hNeBot hAEq using fun χ : Gal(K'/K) →* ℂˣ => exists_entire_factor_removing_primes (d χ) T hTSpec
  obtain ⟨A1, hA1Spec, hAOneCondition, hAOneEstimate⟩ := exists_entire_factor_removing_primes (HeckeCharacter.trivialValue K') T hTSpec
  have hsum : ∀ χ : Gal(K'/K) →* ℂˣ, ∀ s : ℂ, 1 < s.re → LSeriesSummable
      (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then (d χ).twistedMangoldt n / (Real.log n : ℂ) else 0) s := by
    intro χ s hs
    have hg : LSeriesSummable ((1 / (Real.log 2 : ℂ)) • (d χ).twistedMangoldt) s :=
      (HeckeCharacter.twistedMangoldt_summable (d χ) hs).smul _
    refine Summable.of_norm_bounded (Summable.norm hg) fun n => LSeries.norm_term_le s ?_
    have hLog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rcases lt_or_ge n 2 with hn | hn
      · interval_cases n <;> simp <;> positivity
      · have hLog2Le : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
        rw [norm_div, norm_mul, norm_div, norm_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hLog2Pos, abs_of_pos (hLog2Pos.trans_le hLog2Le),
          one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hLog2Pos hLog2Le
    · rw [norm_zero]
      exact norm_nonneg _
  have hProdFactor : ∀ s : ℂ, 1 < s.re →
      A1 s * dedekindZeta K' s = ∏ χ ∈ Chebotarev.galoisCharacters K K', A χ s * f χ s := by
    intro s hs
    have h1 : ∀ χ : Gal(K'/K) →* ℂˣ, A χ s * f χ s = exp (LSeries
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then (d χ).twistedMangoldt n / (Real.log n : ℂ) else 0) s) := by
      intro χ
      rw [hfeq χ s hs]
      simp only [hNonzero χ, ↓reduceIte, one_mul]
      exact hAEq χ s hs
    rw [Finset.prod_congr rfl fun χ _ => h1 χ, ← Complex.exp_sum,
      ← LSeries_sum fun χ _ => hsum χ s hs, ← HeckeCharacter.one_lSeries_eq_dedekindZeta (K := K') s, hAOneEstimate s hs]
    congr 2
    funext n
    rw [Finset.sum_apply]
    split_ifs with h
    · rw [hΛ n h, Finset.sum_div]
    · simp
  have hres := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K'
  have hA1Tendsto : Tendsto (fun x : ℝ => A1 x) (𝓝[>] 1) (𝓝 (A1 1)) := by
    have := (hA1Spec.continuous.comp continuous_ofReal).tendsto 1
    exact this.mono_left nhdsWithin_le_nhds
  have hL := hA1Tendsto.mul hres
  have hR : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ Chebotarev.galoisCharacters K K', A χ x * f χ x)
      (𝓝[>] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ Chebotarev.galoisCharacters K K', A χ x * f χ x) :=
      (continuous_ofReal.sub continuous_const).mul (continuous_finsetProd _ fun χ _ =>
        ((hDiff9 χ).continuous.comp continuous_ofReal).mul ((hfd χ).continuous.comp continuous_ofReal))
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  have heq : (fun x : ℝ => A1 x * ((x - 1 : ℝ) * dedekindZeta K' x)) =ᶠ[𝓝[>] 1]
      (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ Chebotarev.galoisCharacters K K', A χ x * f χ x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← hProdFactor x (by simpa using hx)]
    push_cast
    ring
  have hlim := tendsto_nhds_unique_of_eventuallyEq (by simpa using hL) hR heq
  rcases mul_eq_zero.mp hlim with h | h
  · exact hAOneCondition _ (by simp) h
  · exact dedekindZeta_residue_ne_zero K' (by exact_mod_cast h)

end

end Deduction2.ZetaDivisibility
