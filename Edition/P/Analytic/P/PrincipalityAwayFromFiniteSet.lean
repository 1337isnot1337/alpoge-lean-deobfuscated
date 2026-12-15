/- Reading edition
Shows that two Hecke characters agreeing at all primes outside a nonzero ideal are
simultaneously principal or not, assuming analytic continuation of Hecke L-functions.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.T.TrivialHeckeCharacterAndCoefficients
import P.Analytic.R.RemovingFinitelyManyEulerFactors
import P.Analytic.E.EntireContinuationOfHeckeLSeries

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex Filter Topology

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem isPrincipal_of_eq_away_from (hhk : heckeAnalyticContinuation) (c d : HeckeCharacter K) (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p)
    (hc : c.isPrincipal2) : d.isPrincipal2 := by
  classical
  by_contra hd
  set T : Finset ℕ := (Ideal.absNorm (a * c.modulus)).primeFactors with hTDef
  have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have hNormNeZero : Ideal.absNorm (a * c.modulus) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact mul_ne_zero ha c.mapBot
  have hAllPlaces : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal) → d.toFun v.asIdeal = 1 := by
    intro v hWitness
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    have hnle : ¬ a * c.modulus ≤ v.asIdeal := by
      intro hle
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
      have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]
        exact v.isPrime.ne_top
      have hmem : (Ideal.absNorm v.asIdeal).minFac ∈ T :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, (Nat.minFac_dvd _).trans hdvd, hNormNeZero⟩
      exact hWitness _ hmem (Nat.minFac_dvd _)
    have hna : ¬ a ≤ v.asIdeal := fun hle => hnle (Ideal.mul_le_left.trans hle)
    have hnm : ¬ c.modulus ≤ v.asIdeal := fun hle => hnle (Ideal.mul_le_right.trans hle)
    have hcop : IsCoprime v.asIdeal c.modulus :=
      Ideal.isCoprime_iff_sup_eq.mpr
        (hmax.out.2 _ (lt_of_le_of_ne le_sup_left fun e => hnm (le_sup_right.trans e.ge)))
    rw [← h v.asIdeal hmax hna]
    exact hc v.asIdeal v.ne_bot hcop
  have hvm : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) → d.twistedMangoldt n = (HeckeCharacter.trivialValue K).twistedMangoldt n := by
    intro n hn
    unfold HeckeCharacter.twistedMangoldt
    refine finsum_congr fun v => Finset.sum_congr rfl fun k hk => ?_
    by_cases hNormPowEq : Ideal.absNorm v.asIdeal ^ k = n
    · have hOneLeK : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hWitness : ∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal := fun ℓ hℓ hdvd =>
        hn ℓ hℓ (by rw [← hNormPowEq]; exact dvd_pow hdvd (by omega))
      rw [if_pos hNormPowEq, if_pos hNormPowEq, hAllPlaces v hWitness]
      rfl
    · rw [if_neg hNormPowEq, if_neg hNormPowEq]
  obtain ⟨auxFactor, hAdd, -, hAuxSpec⟩ := exists_entire_factor_removing_primes d T hT
  obtain ⟨A1, hAOneBound, hA1Spec, hA1⟩ := exists_entire_factor_removing_primes (HeckeCharacter.trivialValue K) T hT
  have hZetaFactor : ∀ s : ℂ, 1 < s.re → auxFactor s * d.lSeries s = A1 s * dedekindZeta K s := by
    intro s hs
    rw [hAuxSpec s hs, ← HeckeCharacter.one_lSeries_eq_dedekindZeta (K := K) s, hA1 s hs]
    congr 2
    funext n
    by_cases hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n
    · rw [if_pos hn, if_pos hn, hvm n hn]
    · rw [if_neg hn, if_neg hn]
  obtain ⟨f, hfd, hf⟩ := exists_entire_pole_removed_lSeries hhk d
  have hf' : ∀ s : ℂ, 1 < s.re → f s = d.lSeries s := fun s hs => by
    rw [hf s hs, if_neg hd, one_mul]
  have hcont : Continuous (fun x : ℝ => ((x : ℂ) - 1) * (auxFactor x * f x)) :=
    (continuous_ofReal.sub continuous_const).mul
      ((hAdd.continuous.comp continuous_ofReal).mul (hfd.continuous.comp continuous_ofReal))
  have h0 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * (auxFactor x * f x)) (𝓝[>] 1) (𝓝 0) := by
    convert (hcont.tendsto 1).mono_left nhdsWithin_le_nhds using 2
    simp
  have hA1Tendsto : Tendsto (fun x : ℝ => A1 x) (𝓝[>] 1) (𝓝 (A1 1)) := by
    convert ((hAOneBound.continuous.comp continuous_ofReal).tendsto 1).mono_left nhdsWithin_le_nhds
      using 2 <;> simp [Function.comp_def]
  have h1 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * (auxFactor x * f x)) (𝓝[>] 1)
      (𝓝 (A1 1 * (dedekindZeta_residue K : ℂ))) := by
    refine (hA1Tendsto.mul (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 1 < (x : ℂ).re := by simpa using hx
    rw [hf' x hx', hZetaFactor x hx']
    ring
  have heq := tendsto_nhds_unique h0 h1
  exact mul_ne_zero (hA1Spec 1 (by simp)) (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
    heq.symm

theorem isPrincipal_iff_of_eq_away_from (hhk : heckeAnalyticContinuation) {c d : HeckeCharacter K} (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p) :
    c.isPrincipal2 ↔ d.isPrincipal2 :=
  ⟨isPrincipal_of_eq_away_from hhk c d a ha h,
    isPrincipal_of_eq_away_from hhk d c a ha fun p hp hap => (h p hp hap).symm⟩

end

end Deduction2.ZetaDivisibility
