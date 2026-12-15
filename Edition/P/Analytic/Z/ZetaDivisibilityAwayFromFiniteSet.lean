/- Reading edition
Shows that zeta divisibility transfers between two Hecke characters agreeing at all
maximal ideals not containing a fixed nonzero ideal, assuming analytic continuation of
Hecke L-functions.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeLFunctionDividesDedekindZeta
import P.Analytic.R.RemovingFinitelyManyEulerFactors
import P.Analytic.E.EntireContinuationOfHeckeLSeries
import P.Analytic.P.PrincipalityAwayFromFiniteSet

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem dividesDedekindZeta_of_eq_away_from (hhk : heckeAnalyticContinuation) {c d : HeckeCharacter K} (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p)
    {M : Type} [Field M] [NumberField M] (hd : dividesDedekindZeta d M) : dividesDedekindZeta c M := by
  obtain ⟨f, E, g, hf, hE, hg, hfeq, hBlockRelation, hAuxBlockCompatibility⟩ := hd
  set T : Finset ℕ := (Ideal.absNorm a).primeFactors with hTDef
  have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have hAbsNormNeZero : Ideal.absNorm a ≠ 0 := fun h0 => ha (Ideal.absNorm_eq_zero_iff.mp h0)
  have hvm : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) → c.twistedMangoldt n = d.twistedMangoldt n := by
    intro n hn
    unfold HeckeCharacter.twistedMangoldt
    refine finsum_congr (fun v => Finset.sum_congr rfl (fun k hk => ?_))
    split_ifs with hNormPowEq
    · have hOneLeK : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hnot : ¬ a ≤ v.asIdeal := by
        intro hle
        have hdvd : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm a := Ideal.absNorm_dvd_absNorm_of_le hle
        have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
          intro h1
          exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        obtain ⟨p, hp, hPrimeDvd⟩ := Nat.exists_prime_and_dvd hne1
        have hpT : p ∈ T := Nat.mem_primeFactors.mpr ⟨hp, hPrimeDvd.trans hdvd, hAbsNormNeZero⟩
        apply hn p hpT
        rw [← hNormPowEq]
        exact hPrimeDvd.trans (dvd_pow_self _ (by omega))
      rw [h v.asIdeal v.isMaximal hnot]
    · rfl
  obtain ⟨factorC, hGHolo, hUpperC, hLimitC⟩ := Deduction2.ZetaDivisibility.exists_entire_factor_removing_primes c T hT
  obtain ⟨factorD, hDiff9, hUpperD2, hLimitD⟩ := Deduction2.ZetaDivisibility.exists_entire_factor_removing_primes d T hT
  have hS : (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.twistedMangoldt n / (Real.log n : ℂ) else 0) =
      (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then d.twistedMangoldt n / (Real.log n : ℂ) else 0) := by
    funext n
    split_ifs with hn
    · rw [hvm n hn]
    · rfl
  have hLSeriesProductEq : ∀ s : ℂ, 1 < s.re → factorC s * c.lSeries s = factorD s * d.lSeries s := by
    intro s hs
    rw [hLimitC s hs, hLimitD s hs, hS]
  have hP : c.isPrincipal2 ↔ d.isPrincipal2 := Deduction2.ZetaDivisibility.isPrincipal_iff_of_eq_away_from hhk a ha h
  obtain ⟨auxFunction, hfc, hCompat18⟩ := Deduction2.ZetaDivisibility.exists_entire_pole_removed_lSeries hhk c
  classical
  refine ⟨auxFunction, fun s ↦ factorD s * E s, fun s ↦ factorC s * g s, hfc, hDiff9.mul hE, hGHolo.mul hg, hCompat18, ?_, ?_⟩
  · intro s hs
    exact mul_ne_zero (hUpperD2 s hs) (hBlockRelation s hs)
  · intro s hs
    have hpr : (if c.isPrincipal2 then s - 1 else 1) = (if d.isPrincipal2 then s - 1 else 1) := by
      by_cases hc : c.isPrincipal2
      · simp [hc, hP.mp hc]
      · simp [hc, mt hP.mpr hc]
    have h1 := hAuxBlockCompatibility s hs
    have h2 := hLSeriesProductEq s hs
    have h3 := hCompat18 s hs
    have h4 := hfeq s hs
    calc auxFunction s * (factorC s * g s) = (if c.isPrincipal2 then s - 1 else 1) * (factorC s * c.lSeries s) * g s := by
          rw [h3]; ring
      _ = (if d.isPrincipal2 then s - 1 else 1) * (factorD s * d.lSeries s) * g s := by rw [hpr, h2]
      _ = factorD s * (f s * g s) := by rw [h4]; ring
      _ = factorD s * E s * ((s - 1) * dedekindZeta M s) := by rw [h1]; ring

end

end Deduction2.ZetaDivisibility
