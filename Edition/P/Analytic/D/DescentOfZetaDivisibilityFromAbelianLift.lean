/- Reading edition
Shows that if the base change of a Hecke character to an abelian Galois extension divides
a Dedekind zeta function in the analytic sense, then so does the original character, using
summability comparisons of log coefficients.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeLFunctionDividesDedekindZeta
import P.Analytic.Z.ZetaDivisibilityAwayFromFiniteSet
import P.Analytic.E.EntireContinuationOfHeckeLSeries
import P.Analytic.R.RemovingFinitelyManyEulerFactors
import P.Analytic.P.ProductOfHeckeCharacters
import P.Analytic.T.TwistedMangoldtDecompositionInLift
import P.Analytic.C.CountingPrincipalTwists
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.T.TrivialCharacterRealizesDedekindZeta
import P.Analytic.R.RamifiedPrimesFiniteness
import P.Analytic.H.HeckeLSeriesEulerLogarithm

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

private def coprimeLogCoeff {F : Type} [Field F] [NumberField F] (c : HeckeCharacter F) (T : Finset ℕ)
    (n : ℕ) : ℂ :=
  if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.twistedMangoldt n / (Real.log n : ℂ) else 0

private lemma norm_div_log_le (x : ℂ) (n : ℕ) :
    ‖x / (Real.log n : ℂ)‖ ≤ (Real.log 2)⁻¹ * ‖x‖ := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp <;> positivity
  · have hLogTwoLeLogN : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h2.trans_le hLogTwoLeLogN),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg x) h2 hLogTwoLeLogN

private lemma lseriesSummable_of_norm_le_mul {f g : ℕ → ℂ} {s : ℂ} (hg : LSeriesSummable g s) (C : ℝ)
    (h : ∀ n, ‖f n‖ ≤ C * ‖g n‖) : LSeriesSummable f s := by
  unfold LSeriesSummable at *
  refine Summable.of_norm_bounded (hg.norm.mul_left C) fun n => ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · simp
  · rw [← mul_div_assoc]
    gcongr
    exact h n

private lemma lseriesSummable_coprimeLogCoeff {F : Type} [Field F] [NumberField F] (c : HeckeCharacter F)
    (T : Finset ℕ) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (coprimeLogCoeff c T) s := by
  refine lseriesSummable_of_norm_le_mul (c.twistedMangoldt_summable hs) (Real.log 2)⁻¹ fun n => ?_
  unfold coprimeLogCoeff
  split_ifs
  · exact norm_div_log_le _ _
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [norm_zero]
    positivity

private lemma exists_prime_factor_mem_of_maximal {F : Type} [Field F] [NumberField F] (p : Ideal (𝓞 F))
    (hp : p.IsMaximal) : ∃ ℓ ∈ (Ideal.absNorm p).primeFactors, (ℓ : 𝓞 F) ∈ p := by
  have hAbsNormPNeZero : Ideal.absNorm p ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ideal.IsMaximal.ne_bot_of_isIntegral_int p
  have hmem : ((Ideal.absNorm p : ℕ) : 𝓞 F) ∈ p := Ideal.absNorm_mem p
  have hprime : p.IsPrime := hp.isPrime
  rw [← Nat.prod_factorization_pow_eq_self hAbsNormPNeZero, Finsupp.prod, Nat.cast_prod] at hmem
  obtain ⟨ℓ, hℓ, hFactorMem⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  refine ⟨ℓ, by simpa using hℓ, ?_⟩
  rw [Nat.cast_pow] at hFactorMem
  exact hprime.mem_of_pow_mem _ hFactorMem

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem dividesDedekindZeta_of_lift (hr : galoisCharacterRealization) (hhk : heckeAnalyticContinuation)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : HeckeCharacter K) (c' : HeckeCharacter K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    {M : Type} [Field M] [NumberField M] (h : dividesDedekindZeta c' M) : dividesDedekindZeta c M := by
  classical
  choose d hdDiff hd using fun χ : Gal(K'/K) →* ℂˣ => exists_product_character c (Chebotarev.realizingHeckeCharacter hr χ)
  obtain ⟨R, hR⟩ := RayNormReciprocity.NormIndex.exists_finset_ramified_primes (K := K) (M := K')
  let T : Finset ℕ := R.biUnion fun p => (Ideal.absNorm p).primeFactors
  have hMemTPrime : ∀ ℓ ∈ T, ℓ.Prime := by
    intro ℓ hℓ
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hℓ
    exact Nat.prime_of_mem_primeFactors hp
  have hT : ∀ p : Ideal (𝓞 K), p.IsMaximal → RayNormReciprocity.isRamifiedPrime K K' p →
      ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p := by
    intro p hp hPCondition
    obtain ⟨ℓ, hℓ, hmem⟩ := exists_prime_factor_mem_of_maximal p hp
    exact ⟨ℓ, Finset.mem_biUnion.mpr ⟨p, (hR p).2 ⟨hp, hPCondition⟩, hℓ⟩, hmem⟩
  obtain ⟨A', hAuxAFirst, hAuxASecond, hAuxAThird⟩ := exists_entire_factor_removing_primes c' T hMemTPrime
  choose A hDiff9 hANe hExpEq5 using fun χ : Gal(K'/K) →* ℂˣ => exists_entire_factor_removing_primes (d χ) T hMemTPrime
  obtain ⟨f', -, hfPrimeEq⟩ := exists_entire_pole_removed_lSeries hhk c'
  choose F hDifferentiable2 hFEq using fun χ : Gal(K'/K) →* ℂˣ => exists_entire_pole_removed_lSeries hhk (d χ)
  obtain ⟨f, E, g, -, hECondition, hgd, hfe, hGCondition, hfg⟩ := h
  have hsum : coprimeLogCoeff c' T = ∑ χ ∈ Chebotarev.galoisCharacters K K', coprimeLogCoeff (d χ) T := by
    funext n
    rw [Finset.sum_apply]
    unfold coprimeLogCoeff
    by_cases hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n
    · rw [if_pos hn, mangoldt_lift_eq_sum_twists hr hab c c' hc' d hd T hT n hn, Finset.sum_div]
      exact Finset.sum_congr rfl fun χ _ => (if_pos hn).symm
    · rw [if_neg hn]
      exact (Finset.sum_eq_zero fun χ _ => if_neg hn).symm
  have hcard := card_principal_twists_eq hr hhk hab c c' hc' d hd
  have hProductIdentity : ∀ s : ℂ, 1 < s.re →
      A' s * f' s = ∏ χ ∈ Chebotarev.galoisCharacters K K', (A χ s * F χ s) := by
    intro s hs
    have h1 : ∀ χ ∈ Chebotarev.galoisCharacters K K', A χ s * F χ s =
        (if (d χ).IsPrincipalCharacter then s - 1 else 1) * exp (LSeries (coprimeLogCoeff (d χ) T) s) := by
      intro χ _
      have e : A χ s * (d χ).lSeries s = exp (LSeries (coprimeLogCoeff (d χ) T) s) := hExpEq5 χ s hs
      rw [hFEq χ s hs, ← e]
      ring
    have e' : A' s * c'.lSeries s = exp (LSeries (coprimeLogCoeff c' T) s) := hAuxAThird s hs
    have hL : ∑ χ ∈ Chebotarev.galoisCharacters K K', LSeries (coprimeLogCoeff (d χ) T) s =
        LSeries (coprimeLogCoeff c' T) s := by
      rw [hsum]
      exact (LSeries_sum fun χ _ => lseriesSummable_coprimeLogCoeff (d χ) T hs).symm
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← Complex.exp_sum, hL, ← e',
      hfPrimeEq s hs, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
    split_ifs <;> ring
  have hOneMemExponential : (1 : Gal(K'/K) →* ℂˣ) ∈ Chebotarev.galoisCharacters K K' := by simp [Chebotarev.galoisCharacters]
  have hMaximalIdealProperty : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ (⊤ : Ideal (𝓞 K)) ≤ p →
      c.toFun p = (d 1).toFun p := by
    intro p hp _
    have hPrimeIdealResult := Chebotarev.realizing_trivial_toFun_eq_one (K := K) (L := K') hr
      ⟨p, hp.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int p⟩
    rw [hd 1 p, show (Chebotarev.realizingHeckeCharacter hr (1 : Gal(K'/K) →* ℂˣ)).toFun p = 1 from hPrimeIdealResult, mul_one]
  refine dividesDedekindZeta_of_eq_away_from hhk ⊤ top_ne_bot hMaximalIdealProperty ?_
  refine ⟨F 1, fun s => A' s * E s,
    fun s => (∏ χ ∈ Chebotarev.galoisCharacters K K', A χ s) * (∏ χ ∈ (Chebotarev.galoisCharacters K K').erase 1, F χ s) * g s,
    hDifferentiable2 1, hAuxAFirst.mul hECondition, ?_, hFEq 1, fun s hs => mul_ne_zero (hAuxASecond s hs) (hGCondition s hs), ?_⟩
  · have hProdADifferentiable : Differentiable ℂ (∏ χ ∈ Chebotarev.galoisCharacters K K', A χ) :=
      Differentiable.finsetProd fun χ _ => hDiff9 χ
    have hProdEraseFDifferentiable : Differentiable ℂ (∏ χ ∈ (Chebotarev.galoisCharacters K K').erase 1, F χ) :=
      Differentiable.finsetProd fun χ _ => hDifferentiable2 χ
    rw [Finset.prod_fn] at hProdADifferentiable hProdEraseFDifferentiable
    exact (hProdADifferentiable.mul hProdEraseFDifferentiable).mul hgd
  · intro s hs
    have hff : f' s = f s := by rw [hfPrimeEq s hs, hfe s hs]
    have hProductIdentityAtS := hProductIdentity s hs
    rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ (fun χ => F χ s) hOneMemExponential, hff] at hProductIdentityAtS
    calc F 1 s * ((∏ χ ∈ Chebotarev.galoisCharacters K K', A χ s) *
          (∏ χ ∈ (Chebotarev.galoisCharacters K K').erase 1, F χ s) * g s)
        = ((∏ χ ∈ Chebotarev.galoisCharacters K K', A χ s) *
          (F 1 s * ∏ χ ∈ (Chebotarev.galoisCharacters K K').erase 1, F χ s)) * g s := by ring
      _ = A' s * f s * g s := by rw [hProductIdentityAtS]
      _ = A' s * E s * ((s - 1) * dedekindZeta M s) := by rw [mul_assoc, hfg s hs]; ring

end

end Deduction2.ZetaDivisibility
