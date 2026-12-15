/- Reading edition
Verifies elementary facts used as axioms: identities are smooth and surjective, ideal
pullback is functorial, smoothness descends along pullbacks, and field base-change
projections are flat, surjective and preserve proper ideals.
-/

import Mathlib
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryStepFieldBaseChange
import R.AdditionalResults.B.BoundaryStepBaseChangeCompatibility
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

theorem smooth_id :
    ∀ (X : Scheme.{u}), AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.id X) := by
  intro X
  infer_instance

theorem surjective_id2 :
    ∀ (X : Scheme.{u}), AlgebraicGeometry.Surjective (CategoryTheory.CategoryStruct.id X) := by
  intro X
  constructor
  intro x
  exact ⟨x, rfl⟩

theorem comap_comp2 :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g) := by
  intro X Y Z f g I
  simp

theorem smooth_of_pullback_smooth :
    ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S),
      CategoryTheory.IsPullback σ' ψ φ σ → AlgebraicGeometry.Smooth φ →
        AlgebraicGeometry.Smooth ψ := by
  intro X Y S S' σ σ' φ ψ hpb hφ
  have : AlgebraicGeometry.Smooth φ := hφ
  exact MorphismProperty.of_isPullback hpb hφ

theorem comap_ne_top_of_surjective3 :
    ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData),
      Z ≠ ⊤ → Z.comap h ≠ ⊤ := by
  intro X Y h hsurj Z hSupportNe
  have hNonempty : (↑Z.support : Set ↥X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    exact hSupportNe ((Scheme.IdealSheafData.eq_top_iff_support_empty Z).mpr he)
  obtain ⟨x, hx⟩ := hNonempty
  obtain ⟨y, hy⟩ := hsurj.1 x
  subst hy
  refine (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp ⟨y, ?_⟩
  simpa [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] using hx

theorem flat_field_base_change_proj :
    ∀ (T : ResolutionProblem.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Flat (fieldBaseChangeProjection T K f) := by
  intro T K _ f
  have hFlat : AlgebraicGeometry.Flat (fieldSpecMap T.base K f) := fieldSpecMapFlat ..
  exact MorphismProperty.of_isPullback
    ((CategoryTheory.IsPullback.of_hasPullback T.structureMap2 (fieldSpecMap T.base K f)).flip)
    hFlat

theorem surjective_field_base_change_proj :
    ∀ (T : ResolutionProblem.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Surjective (fieldBaseChangeProjection T K f) := by
  intro T K _ f
  have hsurj : AlgebraicGeometry.Surjective (fieldSpecMap T.base K f) :=
    fieldSpecMapSurjective ..
  exact surjective_of_pullback T.structureMap2
    (CategoryTheory.Limits.pullback.snd T.structureMap2 (fieldSpecMap T.base K f))
    (fieldSpecMap T.base K f) (fieldBaseChangeProjection T K f)
    (CategoryTheory.IsPullback.of_hasPullback T.structureMap2 (fieldSpecMap T.base K f)).flip

theorem comap_field_base_change_ne_top :
    ∀ (T : ResolutionProblem.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (fieldBaseChangeProjection T K f) ≠ ⊤ := by
  intro T K _ f I hI
  have : AlgebraicGeometry.Surjective (fieldBaseChangeProjection T K f) :=
    surjective_field_base_change_proj T K f
  exact comap_ne_top_of_surjective3 _ _ (fieldBaseChangeProjection T K f) I hI

end SchemeGeometry
