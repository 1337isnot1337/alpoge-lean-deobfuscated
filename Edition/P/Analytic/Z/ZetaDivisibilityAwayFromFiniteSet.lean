/- Reading edition
P.M91847 · Why does zeta divisibility pass between Hecke characters agreeing away from a nonzero ideal?

project-zeros · `Deduction2.ZetaDivisibility` (`v648205.w538264`, source line 9).
Combines `dividesDedekindZeta` (`w305961`, `P.M60344`), `exists_entire_factor_removing_primes`
(`w454555`, `P.M03360`), `exists_entire_pole_removed_lSeries` (`w434814`, `P.M48102`), and
`isPrincipal_iff_of_eq_away_from` (`w008666`, `P.M92337`).

Main theorem: `dividesDedekindZeta_of_eq_away_from` (`w759860`, source lines 17–73).
Assumes `hhk : heckeAnalyticContinuation` (`w632576`), `c d : HeckeCharacter K`, a nonzero ideal
`a : Ideal (𝓞 K)` (`ha : a ≠ ⊥`), agreement `c.toFun p = d.toFun p` for every maximal ideal `p`
with `¬ a ≤ p`, a number field `M : Type`, and `dividesDedekindZeta d M`. Proves
`dividesDedekindZeta c M` (the reverse direction holds symmetrically by swapping `c` and `d`).
The condition `ha : a ≠ ⊥` is essential: if `a = ⊥`, no maximal ideal satisfies `¬ ⊥ ≤ p`, so the
agreement hypothesis is vacuous.

1. Removing primes dividing `Ideal.absNorm a` (20–53; write `N(v) := Ideal.absNorm v.asIdeal` and
   `c(v) := c.toFun v.asIdeal`).
   Unpacks the witness `(f, E, g)` for `dividesDedekindZeta d M` (20) and sets
   `T := (Ideal.absNorm a).primeFactors` (nonzero norm by `ha`, 21–23). If `n : ℕ` is coprime to
   every `ℓ ∈ T` and `N(v)^k = n` (`k ≥ 1`), then `¬ a ≤ v.asIdeal` (else a prime divisor `p` of
   `N(v)` lies in `T` and divides `n`), so `c(v) = d(v)` and `c.twistedMangoldt n =
   d.twistedMangoldt n` (24–42). Applying `P.M03360` to `c` and `d` gives entire factors `factorC`
   and `factorD` (nonzero on `0 < s.re`) with `factorC s * c.lSeries s = factorD s * d.lSeries s`
   for `1 < s.re` (43–53).
2. Matching principality and continuation of `c` (54–55).
   `P.M92337` yields `c.IsPrincipalCharacter ↔ d.IsPrincipalCharacter` (54), and `P.M48102` supplies an entire
   `fc` (`w249014`) with `fc s = (if c.IsPrincipalCharacter then s - 1 else 1) * c.lSeries s` for
   `1 < s.re` (55).
3. Witness assembly (57–73).
   Takes the witness triple `(fc, fun s ↦ factorD s * E s, fun s ↦ factorC s * g s)` (57). Rather
   than dividing by `factorC` (which may vanish on `s.re ≤ 0`), `factorC` multiplies `g` and
   `factorD` multiplies `E`. Both `factorD * E` and `factorC * g` are entire; `factorD s * E s ≠ 0`
   on `0 < s.re` (58–59). For `1 < s.re` both prefactors are `s - 1` if principal, else `1`. Thus
   `fc s * (factorC s * g s) = factorD s * E s * ((s - 1) * dedekindZeta M s)` (60–73).

Small-case check: when `a = ⊤` (so `c` and `d` agree at every maximal ideal), `Ideal.absNorm ⊤ = 1`
and `T = ∅`, so `factorC = factorD = 1` and the returned triple reduces to `(fc, E, g)`.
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
  obtain ⟨f, E, g, hf, hE, hg, hfeq, hENeZero, hZetaDivEq⟩ := hd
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
  obtain ⟨factorC, hFactorCDiff, hFactorCNeZero, hFactorCEq⟩ := Deduction2.ZetaDivisibility.exists_entire_factor_removing_primes c T hT
  obtain ⟨factorD, hFactorDDiff, hFactorDNeZero, hFactorDEq⟩ := Deduction2.ZetaDivisibility.exists_entire_factor_removing_primes d T hT
  have hS : (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.twistedMangoldt n / (Real.log n : ℂ) else 0) =
      (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then d.twistedMangoldt n / (Real.log n : ℂ) else 0) := by
    funext n
    split_ifs with hn
    · rw [hvm n hn]
    · rfl
  have hLSeriesProductEq : ∀ s : ℂ, 1 < s.re → factorC s * c.lSeries s = factorD s * d.lSeries s := by
    intro s hs
    rw [hFactorCEq s hs, hFactorDEq s hs, hS]
  have hP : c.IsPrincipalCharacter ↔ d.IsPrincipalCharacter := Deduction2.ZetaDivisibility.isPrincipal_iff_of_eq_away_from hhk a ha h
  obtain ⟨fc, hfc, hfcEq⟩ := Deduction2.ZetaDivisibility.exists_entire_pole_removed_lSeries hhk c
  classical
  refine ⟨fc, fun s ↦ factorD s * E s, fun s ↦ factorC s * g s, hfc, hFactorDDiff.mul hE, hFactorCDiff.mul hg, hfcEq, ?_, ?_⟩
  · intro s hs
    exact mul_ne_zero (hFactorDNeZero s hs) (hENeZero s hs)
  · intro s hs
    have hpr : (if c.IsPrincipalCharacter then s - 1 else 1) = (if d.IsPrincipalCharacter then s - 1 else 1) := by
      by_cases hc : c.IsPrincipalCharacter
      · simp [hc, hP.mp hc]
      · simp [hc, mt hP.mpr hc]
    have h1 := hZetaDivEq s hs
    have h2 := hLSeriesProductEq s hs
    have h3 := hfcEq s hs
    have h4 := hfeq s hs
    calc fc s * (factorC s * g s) = (if c.IsPrincipalCharacter then s - 1 else 1) * (factorC s * c.lSeries s) * g s := by
          rw [h3]; ring
      _ = (if d.IsPrincipalCharacter then s - 1 else 1) * (factorD s * d.lSeries s) * g s := by rw [hpr, h2]
      _ = factorD s * (f s * g s) := by rw [h4]; ring
      _ = factorD s * E s * ((s - 1) * dedekindZeta M s) := by rw [h1]; ring

end

end Deduction2.ZetaDivisibility
