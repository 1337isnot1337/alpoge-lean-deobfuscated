/- Reading edition
Combines local index estimates over a set of good primes and the primes dividing the
modulus to bound their product, times a power of two, by the ray norm quotient size times
a relative index.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.L.LocalIndexProductLowerBound
import P.Analytic.R.RayNormIndexVersusQuotientCard

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem prod_localIndex_le_rayNormCard_mul_relIndex (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p)
    (hUnramified2 : ∀ p : Ideal (𝓞 K), p.IsMaximal → isRamifiedPrime K M p → m ≤ p)
    (hM : HasSupportedIdealRepresentatives M fun Q => Q.under (𝓞 K) ∈ T) :
    (∏ p ∈ T ∪ primeSupport K m, localUnitNormIndex K M p (primeMultiplicity K m p)) * 2 ^ (complexifiedRealPlaces K M).card ≤
      rayNormQuotientCard K M m *
        (rayNormSubgroup K M (T ∪ primeSupport K m) (primeMultiplicity K m)).relIndex (sUnitSubgroup K (T ∪ primeSupport K m)) := by
  classical
  set S := T ∪ primeSupport K m with hS4
  set W := rayNormSubgroup K M S (primeMultiplicity K m) with hW
  set E := sUnitSubgroup K S with hE
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp'
      have hpi : p.IsPrime := (Ideal.prime_iff_isPrime hpr.ne_zero).mp hpr
      exact hpi.isMaximal hpr.ne_zero
  have h1 := prod_localIndex_mul_two_pow_le_index (M := M) S hS (primeMultiplicity K m)
  have h2 := index_rayNorm_sup_sUnit_le_card (M := M) m hm T (fun p h => ⟨(hT p h).1, (hT p h).2⟩) hM
  have h3 : W.relIndex (W ⊔ E) * (W ⊔ E).index = W.index :=
    Subgroup.relIndex_mul_index le_sup_left
  have h4 : W.relIndex (W ⊔ E) = W.relIndex E := Subgroup.relIndex_sup_left E W
  rw [h4] at h3
  calc (∏ p ∈ S, localUnitNormIndex K M p (primeMultiplicity K m p)) * 2 ^ (complexifiedRealPlaces K M).card ≤ W.index := h1
    _ = W.relIndex E * (W ⊔ E).index := h3.symm
    _ ≤ W.relIndex E * rayNormQuotientCard K M m := Nat.mul_le_mul_left _ h2
    _ = rayNormQuotientCard K M m * W.relIndex E := Nat.mul_comm _ _

end NormIndex

end RayNormReciprocity

end Deduction2
