/- Reading edition
Descends a character of a Galois group to the fixed field of its kernel, showing the
induced character agrees after restriction and is injective.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity

namespace Deduction2

namespace RayNormReciprocity

namespace IntermediateField2

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

abbrev characterFixedField (ψ : Gal(L/K) →* ℂˣ) : IntermediateField K L :=
  IntermediateField.fixedField ψ.ker

def inducedFaithfulCharacter (ψ : Gal(L/K) →* ℂˣ) : Gal(↥(characterFixedField ψ)/K) →* ℂˣ :=
  (QuotientGroup.lift ψ.ker ψ le_rfl).comp
    (IsGalois.normalAutEquivQuotient ψ.ker).symm.toMonoidHom

theorem inducedCharacter_restrict_eq (ψ : Gal(L/K) →* ℂˣ) (σ : Gal(L/K)) :
    inducedFaithfulCharacter ψ (AlgEquiv.restrictNormalHom (characterFixedField ψ) σ) = ψ σ := by
  have h : (IsGalois.normalAutEquivQuotient ψ.ker).symm
      (AlgEquiv.restrictNormalHom (characterFixedField ψ) σ) = (QuotientGroup.mk σ : Gal(L/K) ⧸ ψ.ker) := by
    rw [MulEquiv.symm_apply_eq, IsGalois.normalAutEquivQuotient_apply]
  simp only [inducedFaithfulCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h]
  rfl

theorem inducedCharacter_injective (ψ : Gal(L/K) →* ℂˣ) : Function.Injective (inducedFaithfulCharacter ψ) := by
  have hl : Function.Injective (QuotientGroup.lift ψ.ker ψ le_rfl) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [QuotientGroup.eq_one_iff]
      simpa using hx
  exact hl.comp (MulEquiv.injective _)

end

end IntermediateField2

end RayNormReciprocity

end Deduction2
