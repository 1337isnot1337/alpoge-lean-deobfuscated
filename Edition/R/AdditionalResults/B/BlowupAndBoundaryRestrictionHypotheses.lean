/- Reading edition
Formulates hypotheses on blowup restriction to closed subschemes, properness, isomorphism
away from the center and the radical of a restricted boundary product.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def BlowupRestrictionProperty : Prop :=
  ∀ (X X₁ S : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X]
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X)
    (Z : X.IdealSheafData), isBlowup π Z →
    (∀ T ∈ irreducibleComponents (↥S), ¬ (j.base '' T) ⊆ (Z.support : Set ↥X)) →
    ∃ ψ : (strictTransformIdeal π Z j.ker).subscheme ⟶ S,
      ψ ≫ j = (strictTransformIdeal π Z j.ker).subschemeι ≫ π ∧
        isBlowup ψ (Z.comap j)

def BlowupProperness : Prop :=
  ∀ (X X' : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X] (π : X' ⟶ X)
    (Z : X.IdealSheafData), isBlowup π Z → AlgebraicGeometry.IsProper π

def BlowupIsoOffCenter : Prop :=
  ∀ (X X' : Scheme.{u}) (π : X' ⟶ X) (Z : X.IdealSheafData),
    isBlowup π Z →
      CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl)

theorem BlowupRestrictionProperty.apply (h : BlowupRestrictionProperty.{u})
    (X X₁ S : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X]
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (hπ : isBlowup π Z)
    (hS : ∀ T ∈ irreducibleComponents (↥S), ¬ (j.base '' T) ⊆ (Z.support : Set ↥X)) :
    ∃ ψ : (strictTransformIdeal π Z j.ker).subscheme ⟶ S,
      ψ ≫ j = (strictTransformIdeal π Z j.ker).subschemeι ≫ π ∧
        isBlowup ψ (Z.comap j) :=
  h X X₁ S j π Z hπ hS

def RestrictedBoundaryRadicalProperty : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (E : List W.IdealSheafData) (Z : W.IdealSheafData),
    IsSimpleNormalCrossings p E → CenterHasNormalCrossings p Z E →
    ∀ U : (Z.subscheme).Opens, IsClosed (U : Set ↥(Z.subscheme)) →
    (∀ D ∈ E, ∀ T ∈ irreducibleComponents (↥(U.toScheme)),
        ¬ ((U.ι ≫ Z.subschemeι).base '' T) ⊆ (D.support : Set ↥W)) →
    hasSimpleNormalCrossings ((E.prod.comap (U.ι ≫ Z.subschemeι)).radical)

end SchemeGeometry
