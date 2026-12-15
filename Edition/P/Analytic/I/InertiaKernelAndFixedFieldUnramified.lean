/- Reading edition
Shows that a Galois character is trivial on the inertia group of a prime exactly when the
prime below it in the character's fixed field has trivial inertia.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.F.FaithfulCharacterOnFixedField
import P.Analytic.F.FrobeniusAndInertiaRestriction
import P.Analytic.F.FrobeniusAtUnramifiedPrimes

namespace Deduction2

namespace RayNormReciprocity

namespace IntermediateField2

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem inertia_trivial_iff_fixedField_unramified (ψ : Gal(L/K) →* ℂˣ) (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    (∀ g ∈ Q.inertia Gal(L/K), ψ g = 1) ↔
      (Q.under (𝓞 (characterFixedField ψ))).inertia Gal(↥(characterFixedField ψ)/K) = ⊥ := by
  constructor
  · intro h
    have hinv : Algebra.IsInvariant (𝓞 (characterFixedField ψ)) (𝓞 L) ψ.ker := by
      refine ⟨fun x hx => ?_⟩
      have hmem : (x : L) ∈ characterFixedField ψ := by
        rw [IntermediateField.mem_fixedField_iff]
        intro g hg
        have := congrArg (fun y : 𝓞 L => (y : L)) (hx ⟨g, hg⟩)
        exact this
      have hint : IsIntegral ℤ (⟨(x : L), hmem⟩ : characterFixedField ψ) :=
        (isIntegral_algHom_iff ((characterFixedField ψ).val.restrictScalars ℤ)
          (characterFixedField ψ).val.injective).mp x.2
      exact ⟨⟨⟨(x : L), hmem⟩, hint⟩, rfl⟩
    have hKerLeRestrictKer : ψ.ker ≤ (AlgEquiv.restrictNormalHom (characterFixedField ψ)).ker := by
      intro g hg
      rw [MonoidHom.mem_ker] at hg ⊢
      apply inducedCharacter_injective ψ
      rw [inducedCharacter_restrict_eq, hg, map_one]
    have hf : ∀ (g : Gal(L/K)) (x : 𝓞 (characterFixedField ψ)),
        algebraMap (𝓞 (characterFixedField ψ)) (𝓞 L) (AlgEquiv.restrictNormalHom (characterFixedField ψ) g • x) =
          g • algebraMap (𝓞 (characterFixedField ψ)) (𝓞 L) x := by
      intro g x
      apply Subtype.ext
      exact AlgEquiv.restrictNormal_commutes g (characterFixedField ψ) (x : characterFixedField ψ)
    have key := Ideal.map_inertia_of_surjective (AlgEquiv.restrictNormalHom (characterFixedField ψ)) ψ.ker
      (Q.under (𝓞 (characterFixedField ψ))) Q (AlgEquiv.restrictNormalHom_surjective L) hKerLeRestrictKer hf
    rw [eq_bot_iff]
    intro τ hτ
    rw [← key] at hτ
    obtain ⟨g, hg, rfl⟩ := hτ
    rw [Subgroup.mem_bot]
    apply inducedCharacter_injective ψ
    rw [inducedCharacter_restrict_eq, h g hg, map_one]
  · intro h g hg
    have h1 := restrictNormal_mem_inertia (characterFixedField ψ) hg
    rw [h, Subgroup.mem_bot] at h1
    rw [← inducedCharacter_restrict_eq, h1, map_one]

end

end IntermediateField2

end RayNormReciprocity

end Deduction2
