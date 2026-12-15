/- Reading edition
Primes coprime to the modulus that are relative norms of primes above them belong to the
trivial ray norm class.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormPrimeSets
import P.Analytic.R.RayNormRelationEquivalence

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

variable (K M m) in
theorem normPrimesCoprime_subset_trivialRayClassPrimes : normPrimesCoprime K M m ⊆ trivialRayClassPrimes K M m := by
  rintro v ⟨hvm, Q, hQ, hQOverV⟩
  refine ⟨hvm, 1, 1, ⊤, Q, satisfiesRayCondition_one m, satisfiesRayCondition_one m, top_ne_bot, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Ideal.relNorm_bot] at hQOverV
    exact v.ne_bot hQOverV.symm
  · rw [Ideal.isCoprime_iff_sup_eq]
    exact top_sup_eq _
  · rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hNonzero
    have hle : m.map (algebraMap (𝓞 K) (𝓞 M)) ≤ Q := by
      have := hQ.eq_of_le hNonzero le_sup_left
      rw [this]
      exact le_sup_right
    have hm : m ≤ Q.comap (algebraMap (𝓞 K) (𝓞 M)) := Ideal.map_le_iff_le_comap.mp hle
    have hIdealLeComap : v.asIdeal ≤ Q.comap (algebraMap (𝓞 K) (𝓞 M)) := by
      rw [← hQOverV]
      exact Ideal.relNorm_le_comap (𝓞 K) Q
    have htop : v.asIdeal ⊔ m = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hvm
    have hc : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = ⊤ := by
      rw [eq_top_iff, ← htop]
      exact sup_le hIdealLeComap hm
    exact hQ.ne_top (Ideal.comap_eq_top_iff.mp hc)
  · rw [Ideal.span_singleton_one, Ideal.relNorm_top, hQOverV]
    simp

end ResidueRing

end RayNormReciprocity

end Deduction2
