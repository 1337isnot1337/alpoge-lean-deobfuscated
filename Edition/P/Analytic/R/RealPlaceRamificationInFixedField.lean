/- Reading edition
A real place of K becomes complex in the fixed field of the kernel of a Galois character
exactly when the character is nontrivial on the complex conjugation attached to that
place.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.F.FaithfulCharacterOnFixedField
import P.Analytic.C.ComplexifiedRealPlacesViaConjugation

namespace Deduction2

namespace RayNormReciprocity

namespace IntermediateField2

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem mem_complexifiedRealPlaces_fixedField_iff (ψ : Gal(L/K) →* ℂˣ) (v : {v : InfinitePlace K // v.IsReal})
    (φ : L →+* ℂ) (τ : Gal(L/K)) (hφ : φ.comp (algebraMap K L) = v.1.embedding)
    (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ complexifiedRealPlaces K (characterFixedField ψ) ↔ ψ τ ≠ 1 := by
  set M := characterFixedField ψ with hM
  set τ' : Gal(M/K) := AlgEquiv.restrictNormalHom M τ with hτ'
  set φ' : M →+* ℂ := φ.comp (algebraMap M L) with hφ'
  have h1 : φ'.comp (algebraMap K M) = v.1.embedding := by
    rw [hφ', RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq K M L, hφ]
  have h2 : ComplexEmbedding.IsConj φ' τ' := by
    unfold ComplexEmbedding.IsConj at hτ ⊢
    ext y
    have hy := congrArg (fun f : L →+* ℂ => f (algebraMap M L y)) hτ
    simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.coe_comp, Function.comp_apply] at hy ⊢
    rw [hφ']
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [hy, hτ']
    exact congrArg φ (AlgEquiv.restrictNormal_commutes τ M y).symm
  rw [mem_complexifiedRealPlaces_iff_conj_ne_one (K := K) (M := M) v φ' τ' h1 h2]
  rw [← inducedCharacter_restrict_eq ψ τ, ← hτ']
  exact not_congr ((inducedCharacter_injective ψ).eq_iff' (map_one _)).symm

end

end IntermediateField2

end RayNormReciprocity

end Deduction2
