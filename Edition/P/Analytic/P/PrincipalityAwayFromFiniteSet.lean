/- Reading edition
P.M92337 · If two Hecke characters agree away from a nonzero ideal, must both be principal or neither?

project-zeros · `Deduction2.ZetaDivisibility` (`v648205.w538264`, source line 9).
Uses `exists_entire_factor_removing_primes` (`w454555`, `P.M03360`),
`exists_entire_pole_removed_lSeries` (`w434814`, `P.M48102`), `HeckeCharacter.trivialValue`
(`v122109`, `P.M58045`), `one_lSeries_eq_dedekindZeta` (`w618041`, `P.M64010`), and Mathlib's
`tendsto_sub_one_mul_dedekindZeta_nhdsGT` / `dedekindZeta_residue_ne_zero`.

Main theorem: `isPrincipal_iff_of_eq_away_from` (`w008666`, source lines 91–95).
Assumes `hhk : heckeAnalyticContinuation` (`w632576`), `c d : HeckeCharacter K`, a nonzero ideal
`a : Ideal (𝓞 K)` (`ha : a ≠ ⊥`), and `c.toFun p = d.toFun p` for every maximal ideal `p` with
`¬ a ≤ p`. Proves `c.IsPrincipalCharacter ↔ d.IsPrincipalCharacter` (`v137734`). No agreement of `modulus` or
infinite-place `realSignPlaces` is required. The hypothesis `ha : a ≠ ⊥` is essential: at `a = ⊥`,
no maximal ideal satisfies `¬ ⊥ ≤ p`, making the agreement hypothesis vacuous.

The equivalence follows by applying the private implication `isPrincipal_of_eq_away_from`
(`w200585`, 17–89) in both directions. Assuming `c.IsPrincipalCharacter` and `¬ d.IsPrincipalCharacter` (21):
1. Covering bad rational primes (22–46). Sets `T := (Ideal.absNorm (a * c.modulus)).primeFactors`.
   Since `a ≠ ⊥` and `c.modulus ≠ ⊥` (`c.modulus_ne_bot`, `w980209`), the norm is nonzero (24–26). Any
   finite prime `v` whose norm avoids all `ℓ ∈ T` satisfies `¬ a ≤ v.asIdeal` and `IsCoprime
   v.asIdeal c.modulus`, so `d.toFun v.asIdeal = c.toFun v.asIdeal = 1` (`hdEqOneAway`, `w107972`, 27–46).
2. Matching `twistedMangoldt` and removing Euler factors (47–67). For every `n : ℕ` avoiding `T`,
   `d.twistedMangoldt n` equals `(trivialValue K).twistedMangoldt n` (47–57). Applying `P.M03360`
   to `d` and `trivialValue K` produces entire factors `factorD` and `A1` (nonzero on `0 < s.re`)
   with `factorD s * d.lSeries s = A1 s * dedekindZeta K s` for `1 < s.re` (58–67).
3. Pole contradiction at `s = 1` (68–89). Since `¬ d.IsPrincipalCharacter`, `P.M48102` supplies an entire
   `f` agreeing with `d.lSeries` for `1 < s.re` (68–70). Letting real `x → 1⁺`, `(x - 1) *
   (factorD x * f x)` tends to `0` by continuity (71–76), whereas `A1 x * ((x - 1) *
   dedekindZeta K x)` tends to `A1 1 * dedekindZeta_residue K` (77–86). Since `0 < (1 : ℂ).re`, `A1 1 ≠ 0`.
   The nonzero zeta residue makes this limit incompatible with the zero limit (87–89).

Small-case check: when `a = ⊤` and `c = trivialValue K` (so `c.modulus = ⊤`), `a * c.modulus = ⊤`
has norm `1` and `T = 1.primeFactors = ∅`; `d` agrees with `1` at every maximal ideal, so
`d.IsPrincipalCharacter` holds directly.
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
    (hc : c.IsPrincipalCharacter) : d.IsPrincipalCharacter := by
  classical
  by_contra hd
  set T : Finset ℕ := (Ideal.absNorm (a * c.modulus)).primeFactors with hTDef
  have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have hNormNeZero : Ideal.absNorm (a * c.modulus) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact mul_ne_zero ha c.modulus_ne_bot
  have hdEqOneAway : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal) → d.toFun v.asIdeal = 1 := by
    intro v hvCoprimeT
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    have hnle : ¬ a * c.modulus ≤ v.asIdeal := by
      intro hle
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
      have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]
        exact v.isPrime.ne_top
      have hmem : (Ideal.absNorm v.asIdeal).minFac ∈ T :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, (Nat.minFac_dvd _).trans hdvd, hNormNeZero⟩
      exact hvCoprimeT _ hmem (Nat.minFac_dvd _)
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
      have hvCoprimeT : ∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal := fun ℓ hℓ hdvd =>
        hn ℓ hℓ (by rw [← hNormPowEq]; exact dvd_pow hdvd (by omega))
      rw [if_pos hNormPowEq, if_pos hNormPowEq, hdEqOneAway v hvCoprimeT]
      rfl
    · rw [if_neg hNormPowEq, if_neg hNormPowEq]
  obtain ⟨factorD, hAdd, -, hFactorDEq⟩ := exists_entire_factor_removing_primes d T hT
  obtain ⟨A1, hA1Diff, hA1NeZero, hA1⟩ := exists_entire_factor_removing_primes (HeckeCharacter.trivialValue K) T hT
  have hZetaFactor : ∀ s : ℂ, 1 < s.re → factorD s * d.lSeries s = A1 s * dedekindZeta K s := by
    intro s hs
    rw [hFactorDEq s hs, ← HeckeCharacter.one_lSeries_eq_dedekindZeta (K := K) s, hA1 s hs]
    congr 2
    funext n
    by_cases hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n
    · rw [if_pos hn, if_pos hn, hvm n hn]
    · rw [if_neg hn, if_neg hn]
  obtain ⟨f, hfd, hf⟩ := exists_entire_pole_removed_lSeries hhk d
  have hf' : ∀ s : ℂ, 1 < s.re → f s = d.lSeries s := fun s hs => by
    rw [hf s hs, if_neg hd, one_mul]
  have hcont : Continuous (fun x : ℝ => ((x : ℂ) - 1) * (factorD x * f x)) :=
    (continuous_ofReal.sub continuous_const).mul
      ((hAdd.continuous.comp continuous_ofReal).mul (hfd.continuous.comp continuous_ofReal))
  have h0 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * (factorD x * f x)) (𝓝[>] 1) (𝓝 0) := by
    convert (hcont.tendsto 1).mono_left nhdsWithin_le_nhds using 2
    simp
  have hA1Tendsto : Tendsto (fun x : ℝ => A1 x) (𝓝[>] 1) (𝓝 (A1 1)) := by
    convert ((hA1Diff.continuous.comp continuous_ofReal).tendsto 1).mono_left nhdsWithin_le_nhds
      using 2 <;> simp [Function.comp_def]
  have h1 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * (factorD x * f x)) (𝓝[>] 1)
      (𝓝 (A1 1 * (dedekindZeta_residue K : ℂ))) := by
    refine (hA1Tendsto.mul (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 1 < (x : ℂ).re := by simpa using hx
    rw [hf' x hx', hZetaFactor x hx']
    ring
  have heq := tendsto_nhds_unique h0 h1
  exact mul_ne_zero (hA1NeZero 1 (by simp)) (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
    heq.symm

theorem isPrincipal_iff_of_eq_away_from (hhk : heckeAnalyticContinuation) {c d : HeckeCharacter K} (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p) :
    c.IsPrincipalCharacter ↔ d.IsPrincipalCharacter :=
  ⟨isPrincipal_of_eq_away_from hhk c d a ha h,
    isPrincipal_of_eq_away_from hhk d c a ha fun p hp hap => (h p hp hap).symm⟩

end

end Deduction2.ZetaDivisibility
