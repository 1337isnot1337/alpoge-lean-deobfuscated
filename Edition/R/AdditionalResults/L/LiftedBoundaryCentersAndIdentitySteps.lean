/- Reading edition
Identifies the support and smoothness of centers lifted from boundary resolutions and
tracks projections, controlled ideals, and boundary lists after prepending an identity
blowup.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryLiftControlledIdealComparisons
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

theorem pushforward_ideal_eq_ker2 {S X : Scheme.{u}} (f : S ⟶ X) (Z : S.IdealSheafData) :
    pushforwardIdeal f Z = Scheme.Hom.ker (Z.subschemeι ≫ f) :=
  rfl

theorem support_pushforward_closed_immersion {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) :
    (↑(pushforwardIdeal ι Z).support : Set ↥X) = ⇑ι '' (↑Z.support : Set ↥S) := by
  have hqc : AlgebraicGeometry.QuasiCompact (Z.subschemeι ≫ ι) := inferInstance
  have hClosedEmb := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ι
  have hrange : Set.range ⇑Z.subschemeι = (↑Z.support : Set ↥S) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι Z
  have hcomp : Set.range ⇑(Z.subschemeι ≫ ι) = ⇑ι '' (↑Z.support : Set ↥S) := by
    rw [← hrange]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⇑Z.subschemeι y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
  have hclosed : IsClosed (⇑ι '' (↑Z.support : Set ↥S)) :=
    hClosedEmb.isClosedMap _ Z.support.2
  have hsup : (↑(AlgebraicGeometry.Scheme.Hom.ker (Z.subschemeι ≫ ι)).support : Set ↥X)
      = closure (Set.range ⇑(Z.subschemeι ≫ ι)) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
  rw [pushforward_ideal_eq_ker2, hsup, hcomp, hclosed.closure_eq]

private theorem exists_iso_ker_subscheme {W X : Scheme.{u}} (g : W ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ e : W ≅ (Scheme.Hom.ker g).subscheme,
      e.hom ≫ (Scheme.Hom.ker g).subschemeι = g :=
  ⟨asIso (Scheme.Hom.toImage g), Scheme.Hom.toImage_imageι g⟩

private theorem smooth_of_iso_comp2 {A A' B : Scheme.{u}} (e : A ≅ A') (p : A' ⟶ B)
    (h : AlgebraicGeometry.Smooth (e.hom ≫ p)) : AlgebraicGeometry.Smooth p := by
  have : AlgebraicGeometry.Smooth (e.hom ≫ p) := h
  have h2 : AlgebraicGeometry.Smooth (e.inv ≫ e.hom ≫ p) := inferInstance
  simpa using h2

theorem smooth_pushforward_subscheme {S X B : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) (f : X ⟶ B)
    (h : AlgebraicGeometry.Smooth (Z.subschemeι ≫ ι ≫ f)) :
    AlgebraicGeometry.Smooth ((pushforwardIdeal ι Z).subschemeι ≫ f) := by
  have : AlgebraicGeometry.IsClosedImmersion (Z.subschemeι ≫ ι) := inferInstance
  obtain ⟨e, he⟩ := exists_iso_ker_subscheme (Z.subschemeι ≫ ι)
  rw [pushforward_ideal_eq_ker2 ι Z]
  refine smooth_of_iso_comp2 e _ ?_
  rw [← Category.assoc, he, Category.assoc]
  exact h

namespace BlowupSequenceData

theorem prepend_identity_proj_zero {X : Scheme.{u}} (Z : X.IdealSheafData)
    (hDataZ : isBlowup (CategoryStruct.id X) Z) (d : BlowupSequenceData X) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).proj 0 = CategoryStruct.id X := by
  rw [BlowupSequenceData.proj_zero3, BlowupSequenceData.prependIdentityBlowup_isoZero, CategoryTheory.Iso.refl_hom]

theorem prepend_identity_proj_succ {X : Scheme.{u}} (Z : X.IdealSheafData)
    (hDataZ : isBlowup (CategoryStruct.id X) Z) (d : BlowupSequenceData X) (t : ℕ) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).proj (t + 1) = d.proj t := by
  induction t with
  | zero =>
    have e1 : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).proj (0 + 1)
        = (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).map 0 ≫ (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).proj 0 :=
      BlowupSequenceData.proj_succ (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) 0
    have e2 : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).proj 0 = (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).isoZero.hom :=
      BlowupSequenceData.proj_zero3 (BlowupSequenceData.prependIdentityBlowup Z hDataZ d)
    have hIsoZero : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).isoZero = Iso.refl X :=
      BlowupSequenceData.prependIdentityBlowup_isoZero Z hDataZ d
    have hMapZero : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).map 0 = d.isoZero.hom :=
      BlowupSequenceData.prependIdentityBlowup_map_zero Z hDataZ d
    have hProjZero : d.proj 0 = d.isoZero.hom := BlowupSequenceData.proj_zero3 d
    rw [e1, e2, hIsoZero, hMapZero, hProjZero]
    exact Category.comp_id _
  | succ n ih =>
    have e1 : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).proj (n + 1 + 1)
        = (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).map (n + 1) ≫ (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).proj (n + 1) :=
      BlowupSequenceData.proj_succ (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) (n + 1)
    have e2 : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).map (n + 1) = d.map n :=
      BlowupSequenceData.prependIdentityBlowup_map_succ Z hDataZ d n
    rw [e1, e2, ih]
    exact (BlowupSequenceData.proj_succ d n).symm

theorem prepend_identity_controlled_ideal_succ {X : Scheme.{u}} (Z : X.IdealSheafData)
    (hDataZ : isBlowup (CategoryStruct.id X) Z) (d : BlowupSequenceData X)
    (I I₁ : X.IdealSheafData) (m : ℕ)
    (h1 : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).controlledIdeal I m 1 = I₁.comap d.isoZero.hom) (t : ℕ) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).controlledIdeal I m (t + 1) = d.controlledIdeal I₁ m t := by
  induction t with
  | zero => exact h1.trans (d.controlledIdeal_zero I₁ m).symm
  | succ n ih =>
    rewrite [BlowupSequenceData.controlledIdeal_succ (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) I m (n + 1),
      BlowupSequenceData.controlledIdeal_succ d I₁ m n, ih,
      BlowupSequenceData.prependIdentityBlowup_map_succ Z hDataZ d n, BlowupSequenceData.prependIdentityBlowup_center_succ Z hDataZ d n]
    rfl

theorem prepend_identity_boundary_list_succ {X : Scheme.{u}} (Z : X.IdealSheafData)
    (hDataZ : isBlowup (CategoryStruct.id X) Z) (d : BlowupSequenceData X)
    (E E₁ : List X.IdealSheafData)
    (h1 : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).boundaryList2 E 1
      = List.map (fun D => D.comap d.isoZero.hom) E₁) (t : ℕ) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).boundaryList2 E (t + 1) = d.boundaryList2 E₁ t := by
  induction t with
  | zero =>
      rw [BlowupSequenceData.boundaryList_zero]
      exact h1
  | succ n ih =>
      rw [BlowupSequenceData.boundaryList_succ (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) E (n + 1),
        BlowupSequenceData.boundaryList_succ d E₁ n, ih, BlowupSequenceData.prependIdentityBlowup_map_succ Z hDataZ d n,
        BlowupSequenceData.prependIdentityBlowup_center_succ Z hDataZ d n]
      all_goals rfl

end BlowupSequenceData

namespace BoundaryStepCompatibility

theorem lift_boundary_center_smooth (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Smooth
      (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t).subschemeι ≫
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structureMap2)) := by
  have hT := s.smooth_component_union_center t ht
  have hFactor := boundary_stage_map_comp_proj hres hno T j hj I₀ E₀ s hpr t
  have h2 : boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structureMap2)
      = s.structureMap2 t ≫ (boundarySubschemeInclusion T j hj I₀ E₀ ≫ T.structureMap2) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg
          (fun g : ((MarkedBlowupSequenceData.ofMarkedSequence s).obj t ⟶ T.scheme) => g ≫ T.structureMap2)
          hFactor).trans (Category.assoc _ _ _))
  have key : AlgebraicGeometry.Smooth ((s.center t).subschemeι ≫
      (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structureMap2))) :=
    Eq.mpr
      (congrArg
        (fun g : ((MarkedBlowupSequenceData.ofMarkedSequence s).obj t ⟶ Spec (CommRingCat.of T.base)) =>
          AlgebraicGeometry.Smooth ((s.center t).subschemeι ≫ g)) h2)
      hT
  exact Eq.mpr
    (congrArg
      (fun Z : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj t).IdealSheafData =>
        AlgebraicGeometry.Smooth (Z.subschemeι ≫
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structureMap2)))
      (lift_boundary_center_eq_pushforward hres hno T j hj I₀ E₀ s hpr t))
    (smooth_pushforward_subscheme (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) (s.center t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structureMap2) key)

theorem lift_boundary_center_support (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (t : ℕ) :
    (↑((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj t)) =
      ⇑(boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) ''
        (↑((MarkedBlowupSequenceData.ofMarkedSequence s).center t).support :
          Set ↥((MarkedBlowupSequenceData.ofMarkedSequence s).obj t)) := by
  have h1 : (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t =
      pushforwardIdeal (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) (s.center t) :=
    lift_boundary_center_eq_pushforward hres hno T j hj I₀ E₀ s hpr t
  have h2 : (MarkedBlowupSequenceData.ofMarkedSequence s).center t = s.center t :=
    MarkedBlowupSequenceData.ofMarkedSequence_center s t
  rw [h1, h2]
  exact support_pushforward_closed_immersion
    (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) (s.center t)

end BoundaryStepCompatibility

end SchemeGeometry
