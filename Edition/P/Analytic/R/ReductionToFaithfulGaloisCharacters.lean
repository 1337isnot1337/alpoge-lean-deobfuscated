/- Reading edition
Reduces realization of arbitrary complex Galois characters by ideal characters with
prescribed Frobenius and real-place behavior to the injective character case.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.F.FrobeniusCharacterProductMultiplicative
import P.Analytic.F.FaithfulCharacterOnFixedField
import P.Analytic.F.FrobeniusAndInertiaRestriction
import P.Analytic.R.RamificationAndFrobeniusCharacterValues
import P.Analytic.I.InertiaKernelAndFixedFieldUnramified
import P.Analytic.R.RealPlaceRamificationInFixedField
import P.Analytic.H.HeckeCharacterFromSignCondition

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

theorem realization_of_faithful_characters
    (h : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
      [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ), Function.Injective ψ → principalIdealReciprocity K M ψ) :
    galoisCharacterRealization := by
  intro K L _ _ _ _ _ _ ψ
  classical
  obtain ⟨m, hm, hMCondition, hSpan⟩ :=
    h K (IntermediateField2.characterFixedField ψ) (IntermediateField2.inducedFaithfulCharacter ψ) (IntermediateField2.inducedCharacter_injective ψ)
  obtain ⟨c, hCoeffCondition, hCoeffBound, hc⟩ := IntermediateField2.exists_hecke_of_frobenius_sign_condition (IntermediateField2.inducedFaithfulCharacter ψ) hm hSpan
  refine ⟨c, ?_, ?_⟩
  · intro Q _ σ hσ
    have hpu : (Q.under (𝓞 (IntermediateField2.characterFixedField ψ))).under (𝓞 K) = Q.under (𝓞 K) :=
      Ideal.under_under (A := 𝓞 K) (B := 𝓞 (IntermediateField2.characterFixedField ψ)) Q
    have hp : (Q.under (𝓞 K)).IsMaximal := inferInstance
    have hp0 : Q.under (𝓞 K) ≠ ⊥ :=
      Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
    rw [hc]
    by_cases hI : ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1
    · rw [if_pos hI]
      have hbot := (IntermediateField2.inertia_trivial_iff_fixedField_unramified ψ Q).1 hI
      have hnr : ¬ isRamifiedPrime K (IntermediateField2.characterFixedField ψ) (Q.under (𝓞 K)) := by
        rw [← hpu, IntermediateField2.isRamifiedPrime_under_iff_inertia_ne_bot]
        exact not_not.2 hbot
      have hnle : ¬ m ≤ Q.under (𝓞 K) := fun hle => hnr ((hMCondition _ hp).1 hle)
      have hcop : IsCoprime (Q.under (𝓞 K)) m := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra hNonzero
        exact hnle (le_sup_right.trans (hp.eq_of_le hNonzero le_sup_left).ge)
      rw [if_pos ⟨hp0, hcop⟩, frobeniusCharProd_prime _ hp hp0]
      have hfr := IntermediateField2.character_iterateFrobenius_eq_arithFrob (K := K) (M := IntermediateField2.characterFixedField ψ) (IntermediateField2.inducedFaithfulCharacter ψ)
        (Q := Q.under (𝓞 (IntermediateField2.characterFixedField ψ)))
        (τ := AlgEquiv.restrictNormalHom (IntermediateField2.characterFixedField ψ) σ) (by rwa [hpu])
        (IntermediateField2.isArithFrobAt_restrictNormal2 (IntermediateField2.characterFixedField ψ) hσ)
      rw [hpu] at hfr
      rw [hfr, IntermediateField2.inducedCharacter_restrict_eq]
    · rw [if_neg hI]
      have hr : isRamifiedPrime K (IntermediateField2.characterFixedField ψ) (Q.under (𝓞 K)) := by
        rw [← hpu, IntermediateField2.isRamifiedPrime_under_iff_inertia_ne_bot]
        exact fun hb => hI ((IntermediateField2.inertia_trivial_iff_fixedField_unramified ψ Q).2 hb)
      have hle := (hMCondition _ hp).2 hr
      rw [if_neg]
      rintro ⟨-, hcop⟩
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 hle] at hcop
      exact hp.ne_top hcop
  · intro v φ τ hφ hτ
    rw [hCoeffBound]
    exact IntermediateField2.mem_complexifiedRealPlaces_fixedField_iff ψ v φ τ hφ hτ

end RayNormReciprocity

end Deduction2
