/- Reading edition
Assuming every Galois character is realized by a Hecke character and the Galois group is
abelian, the von Mangoldt function of L equals the sum over characters of the twisted
Mangoldt functions.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.P.PrimeIdealNormBounds
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.C.CharacterPowerSumsAtPrimes
import P.Analytic.M.MangoldtUnderExtensionBase

namespace Deduction2
namespace Chebotarev

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem numberFieldMangoldt_eq_sum_twisted (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (n : ℕ) :
    (ChebyshevBounds.numberFieldMangoldt L n : ℂ) = ∑ ψ ∈ galoisCharacters K L, (realizingHeckeCharacter hr ψ).twistedMangoldt n := by
  classical
  have hT := ChebyshevBounds.finite_primes_absNorm_le (K := K) n
  have hsupp : ∀ {M : Type} [AddCommMonoid M] (f : HeightOneSpectrum (𝓞 K) → ℕ → M),
      (∀ v k, 1 ≤ k → n < Ideal.absNorm v.asIdeal → f v k = 0) →
      (Function.support fun v => ∑ k ∈ Finset.Icc 1 n, f v k) ⊆ hT.toFinset := by
    intro M _ f hf v hvMem
    have hle : Ideal.absNorm v.asIdeal ≤ n := by
      by_contra hle
      exact hvMem (Finset.sum_eq_zero fun k hk => hf v k (Finset.mem_Icc.1 hk).1 (not_le.1 hle))
    simpa using hle
  have hLargeNorm : ∀ (v : HeightOneSpectrum (𝓞 K)) (k : ℕ), 1 ≤ k → n < Ideal.absNorm v.asIdeal →
      Ideal.absNorm v.asIdeal ^ k ≠ n := fun v k hk h =>
    (lt_of_lt_of_le h (Nat.le_self_pow (by omega) _)).ne'
  rw [numberFieldMangoldt_eq_base_finsum (K := K) (L := L) n,
    finsum_eq_sum_of_support_subset _ (hsupp (fun v j =>
      if Ideal.absNorm v.asIdeal ^ j = n ∧ v.asIdeal.inertiaDegIn (𝓞 L) ∣ j then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0)
      fun v k hk h => by simp [hLargeNorm v k hk h])]
  unfold HeckeCharacter.twistedMangoldt
  rw [Finset.sum_congr rfl fun ψ _ => finsum_eq_sum_of_support_subset _ (hsupp (fun v k =>
      if Ideal.absNorm v.asIdeal ^ k = n then
        (realizingHeckeCharacter hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0)
      fun v k hk h => by simp [hLargeNorm v k hk h])]
  rw [Complex.ofReal_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.ofReal_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases h : Ideal.absNorm v.asIdeal ^ k = n
  · simp only [h, true_and, ↓reduceIte]
    rw [← Finset.sum_mul, sum_characters_pow_eq hr hab v (Finset.mem_Icc.1 hk).1]
    split_ifs <;> simp
  · simp [h]

end

end Chebotarev
end Deduction2
