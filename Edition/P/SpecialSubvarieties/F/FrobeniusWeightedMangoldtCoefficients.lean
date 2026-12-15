/- Reading edition
Expresses the character-weighted coefficient attached to a Galois element as a finite sum
over primes and exponents, weighting log N(v) by the Frobenius moment whenever N(v)^k
equals n.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.P.PrimeIdealNormBounds
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.C.ChebotarevCharacterMoments

namespace Deduction2
namespace Chebotarev

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem characterWeightedCoeff_eq_finsum (hr : galoisCharacterRealization) (σ : Gal(L/K)) (n : ℕ) :
    characterWeightedCoeff hr σ n = ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * frobeniusMomentSum hr σ v k else 0 := by
  classical
  set S := (ChebyshevBounds.finite_primes_absNorm_le (K := K) n).toFinset with hS
  have key : ∀ g : HeightOneSpectrum (𝓞 K) → ℕ → ℂ,
      (∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then g v k else 0) =
      ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then g v k else 0 := by
    intro g
    apply finsum_eq_sum_of_support_subset
    intro v hvSupport
    rw [Function.mem_support] at hvSupport
    obtain ⟨k, hk, hTermNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvSupport
    have hNormPowEqN : Ideal.absNorm v.asIdeal ^ k = n := by
      by_contra h
      exact hTermNeZero (by simp [h])
    have hKNeZero : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    rw [hS, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [← hNormPowEqN]
    exact Nat.le_self_pow hKNeZero _
  have e1 : ∀ ψ ∈ galoisCharacters K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (realizingHeckeCharacter hr ψ).twistedMangoldt n =
      (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then
          (realizingHeckeCharacter hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)
        else 0 := by
    intro ψ _
    congr 1
    have h := key (fun v k ↦
      (realizingHeckeCharacter hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
    beta_reduce at h
    exact h
  have e2 := key (fun v k ↦ (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * frobeniusMomentSum hr σ v k)
  beta_reduce at e2
  rw [e2]
  unfold characterWeightedCoeff
  rw [Finset.sum_congr rfl e1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with h
  · simp only [frobeniusMomentSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ ↦ by ring
  · simp

end

end Chebotarev
end Deduction2
