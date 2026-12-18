/- Reading edition
Rewrites a Hecke gamma factor as powers of Γℝ(s) and Γℝ(s+1), and shows the product over
realizing characters equals the Dedekind gamma factor of the top field.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.C.CharacterOrthogonalityForSubgroups
import P.SpecialSubvarieties.A.AbelianCharacterComplexPlaceCount

namespace Deduction2
namespace Chebotarev

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem gammaFactor_eq_gammaR_powers {K : Type} [Field K] [NumberField K] (c : HeckeCharacter K) (s : ℂ) :
    c.heckeGammaFactor s = Gammaℝ s ^ (nrRealPlaces K - c.realSignPlaces.card + nrComplexPlaces K) *
      Gammaℝ (s + 1) ^ (c.realSignPlaces.card + nrComplexPlaces K) := by
  unfold HeckeCharacter.heckeGammaFactor
  rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, pow_add, pow_add]
  ring

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem prod_gammaFactor_eq_dedekind_gamma (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a) (s : ℂ) :
    ∏ ψ ∈ galoisCharacters K L, (realizingHeckeCharacter hr ψ).heckeGammaFactor s =
      Gammaℝ s ^ nrRealPlaces L * Gammaℂ s ^ nrComplexPlaces L := by
  simp_rw [gammaFactor_eq_gammaR_powers]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    ← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, ← mul_assoc, ← pow_add]
  have hcard : (galoisCharacters K L).card = Nat.card Gal(L/K) := card_characters_eq hab
  have hS := sum_support_card_add_complex_places hr hab
  have hle : ∀ ψ ∈ galoisCharacters K L, (realizingHeckeCharacter hr ψ).realSignPlaces.card ≤ nrRealPlaces K := fun ψ _ => by
    classical
    convert Finset.card_le_univ (realizingHeckeCharacter hr ψ).realSignPlaces
  have hfin : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hFinrankMul : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have hCardGal : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  have hK := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hL := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank L
  have h2 : ∑ ψ ∈ galoisCharacters K L, ((realizingHeckeCharacter hr ψ).realSignPlaces.card + nrComplexPlaces K) =
      nrComplexPlaces L := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, hS]
  have hSumEq : ∑ ψ ∈ galoisCharacters K L, ((nrRealPlaces K - (realizingHeckeCharacter hr ψ).realSignPlaces.card +
      nrComplexPlaces K) + (realizingHeckeCharacter hr ψ).realSignPlaces.card) =
      Nat.card Gal(L/K) * (nrRealPlaces K + nrComplexPlaces K) := by
    rw [Finset.sum_congr rfl (g := fun _ => nrRealPlaces K + nrComplexPlaces K)
      (fun ψ hψ => by have := hle ψ hψ; omega), Finset.sum_const, smul_eq_mul, hcard]
  rw [Finset.sum_add_distrib] at hSumEq
  have h1 : ∑ ψ ∈ galoisCharacters K L, (nrRealPlaces K - (realizingHeckeCharacter hr ψ).realSignPlaces.card +
      nrComplexPlaces K) = nrRealPlaces L + nrComplexPlaces L := by
    rw [← hCardGal] at hFinrankMul
    rw [← hK, ← hL] at hFinrankMul
    generalize ∑ ψ ∈ galoisCharacters K L, (nrRealPlaces K - (realizingHeckeCharacter hr ψ).realSignPlaces.card +
      nrComplexPlaces K) = X at hSumEq ⊢
    generalize ∑ ψ ∈ galoisCharacters K L, (realizingHeckeCharacter hr ψ).realSignPlaces.card = S at hSumEq hS
    generalize Nat.card Gal(L/K) = n at hSumEq hS hFinrankMul
    generalize nrRealPlaces L = a at hFinrankMul ⊢
    generalize nrComplexPlaces L = b at hFinrankMul hS ⊢
    generalize nrRealPlaces K = c at hFinrankMul hSumEq
    generalize nrComplexPlaces K = d at hFinrankMul hSumEq hS
    have e1 : (c + 2 * d) * n = n * c + 2 * (n * d) := by ring
    have e2 : n * (c + d) = n * c + n * d := by ring
    rw [e1] at hFinrankMul
    rw [e2] at hSumEq
    generalize n * c = hNormHeight2 at hFinrankMul hSumEq
    generalize n * d = nd at hFinrankMul hSumEq hS
    omega
  rw [h1, h2]

end

end Chebotarev
end Deduction2
