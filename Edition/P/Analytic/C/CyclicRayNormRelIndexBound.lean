/- Reading edition
For a cyclic extension and a set S containing ramified primes, bounds the degree times the
relative index of the ray norm subgroup in S-units by local factors times 2 to the
complexified places.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.S.SUnitHerbrandQuotient
import P.Analytic.S.SUnitTateCohomologyVanishing
import P.Analytic.S.SUnitRayNormIndexBound

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem finrank_mul_relIndex_le (hcyc : IsCyclic Gal(M/K)) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) (hK : HasSupportedIdealRepresentatives K (· ∈ S))
    (hUnramified2 : ∀ p : Ideal (𝓞 K), p.IsMaximal → isRamifiedPrime K M p → p ∈ S) (k : Ideal (𝓞 K) → ℕ) :
    Module.finrank K M * (rayNormSubgroup K M S k).relIndex (sUnitSubgroup K S) ≤
      (∏ p ∈ S, Module.finrank K M / primesAboveCount K M p) * 2 ^ (complexifiedRealPlaces K M).card := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  obtain ⟨hfin, hq⟩ := PrimeSet.sUnits_herbrandQuotient_eq σ hσ S hS
  have h2 := PrimeSet.card_oddTate_sUnits_eq_one σ hσ S hS hK hUnramified2
  have h3 := PrimeSet.relIndex_rayNorm_le_card_tate σ hσ S hS k hfin.1
  unfold CyclicCohomology.herbrandQuotient at hq
  rw [h2, Nat.cast_one, div_one] at hq
  have hn' : (Module.finrank K M : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : Module.finrank K M * Nat.card (CyclicCohomology.FixedPointsModNorm (PrimeSet.restrictedUnitsEnd (PrimeSet.galoisUnitsMap K M σ)
      (PrimeSet.unitsCongruentAwayFrom K M S) (PrimeSet.galoisUnits_mem_sUnits S σ)) (Module.finrank K M)) =
      (∏ p ∈ S, Module.finrank K M / primesAboveCount K M p) * 2 ^ (complexifiedRealPlaces K M).card := by
    have : ((Module.finrank K M : ℕ) : ℚ) * (Nat.card (CyclicCohomology.FixedPointsModNorm (PrimeSet.restrictedUnitsEnd (PrimeSet.galoisUnitsMap K M σ)
      (PrimeSet.unitsCongruentAwayFrom K M S) (PrimeSet.galoisUnits_mem_sUnits S σ)) (Module.finrank K M)) : ℚ) =
      ((∏ p ∈ S, Module.finrank K M / primesAboveCount K M p : ℕ) : ℚ) * 2 ^ (complexifiedRealPlaces K M).card := by
      rw [hq]; field_simp
    exact_mod_cast this
  rw [← key]
  exact Nat.mul_le_mul_left _ h3

end NormIndex

end RayNormReciprocity

end Deduction2
