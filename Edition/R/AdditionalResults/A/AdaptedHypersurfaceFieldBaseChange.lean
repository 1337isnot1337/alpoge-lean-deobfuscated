/- Reading edition
Shows that extending the base field in characteristic zero preserves adapted hypersurfaces
and the simple normal crossings condition for a singleton boundary.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.F.FieldBaseChangeOfNormalCrossings
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothCentersInJacobianCoordinates
import R.AdditionalResults.D.DerivativeIdealsUnderFieldExtension
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.A.AdaptedCoordinatesFromOrder
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.C.CoordinateCoverFieldBaseChange
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem adapted_hypersurface_base_change {k K : Type u} [Field k] [Field K]
    [CharZero k] [CharZero K] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (Spec.map φ))]
    (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData)
    (h : IsAdaptedHypersurface k p A m H) :
    IsAdaptedHypersurface K (pullback.snd p (Spec.map φ))
      (A.comap (pullback.fst p (Spec.map φ))) m
      (H.comap (pullback.fst p (Spec.map φ))) := by
  intro y
  obtain ⟨U, hU, hxU, hSubset⟩ := h ((pullback.fst p (Spec.map φ)).base y)
  have hAffinePre : IsAffineOpen (pullback.fst p (Spec.map φ) ⁻¹ᵁ U) :=
    hU.preimage (pullback.fst p (Spec.map φ))
  refine ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, hAffinePre, hxU, ?_⟩
  rcases hSubset with ⟨hdisj, hSupport⟩ | ⟨n, c, j, hH, hPenultEq⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [order_locus_field_base_change p φ A m, Set.disjoint_left]
      intro a ha ha'
      exact Set.disjoint_left.mp hdisj ha ha'
    · have h1 := restrictIdeal_comap (pullback.fst p (Spec.map φ)) H U
      rw [hSupport, Scheme.IdealSheafData.comap_top] at h1
      exact h1
  · right
    refine ⟨n, c.baseChange9 (field_base_change_is_pullback p φ), j, ?_, ?_⟩
    · refine restrict_ideal_eq_of_span_coordinates hAffinePre
        (c.baseChange9 (field_base_change_is_pullback p φ))
        (H.comap (pullback.fst p (Spec.map φ))) {j} ?_
      rw [Scheme.IdealSheafData.comap_ideal_eq_map H (pullback.fst p (Spec.map φ))
          ⟨U, hU⟩ ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, hAffinePre⟩ le_rfl,
        c.ideal_eq_span_coords hU H {j} hH, Ideal.map_span]
      simp only [Finset.coe_singleton, Set.image_singleton]
      rw [EtaleCoordinateChart.base_change_coord]
    · refine (is_adapted_coordinate_iff_coord_mem K (pullback.snd p (Spec.map φ))
        (A.comap (pullback.fst p (Spec.map φ))) m hAffinePre
        (c.baseChange9 (field_base_change_is_pullback p φ)) j).mpr ?_
      rw [penultimate_ideal_field_base_change p φ m A,
        Scheme.IdealSheafData.comap_ideal_eq_map (penultimateIdeal k p A m)
          (pullback.fst p (Spec.map φ)) ⟨U, hU⟩
          ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, hAffinePre⟩ le_rfl,
        EtaleCoordinateChart.base_change_coord]
      exact Ideal.mem_map_of_mem _ ((is_adapted_coordinate_iff_coord_mem k p A m hU c j).mp hPenultEq)

namespace CoordinateCoverFieldBaseChange

private theorem adapted_hypersurface_field_map (k L : Type u) [Field k] [Field L]
    [CharZero k] [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p] (f : k →+* L)
    [hft : AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (fieldSpecMap k L f))]
    (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData)
    (h : IsAdaptedHypersurface k p A m H) :
    IsAdaptedHypersurface L (pullback.snd p (fieldSpecMap k L f))
      (A.comap (pullback.fst p (fieldSpecMap k L f))) m
      (H.comap (pullback.fst p (fieldSpecMap k L f))) := by
  revert hft
  rw [fieldSpecMap_eq k L f]
  intro hft
  exact @adapted_hypersurface_base_change k L _ _ _ _ X p _ _
    (CommRingCat.ofHom f) hft A m H h

private theorem singleton_snc_field_map (k L : Type u) [Field k] [Field L]
    {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (f : k →+* L)
    (H : X.IdealSheafData) (hNormalCrossings2 : IsSimpleNormalCrossings p [H]) :
    IsSimpleNormalCrossings (pullback.snd p (fieldSpecMap k L f))
      [H.comap (pullback.fst p (fieldSpecMap k L f))] := by
  rw [fieldSpecMap_eq k L f]
  exact simple_normal_crossings_base_change p (CommRingCat.ofHom f) [H] hNormalCrossings2

theorem adapted_snc_field_base_change : AdaptedHypersurfaceFieldBaseChange.{u} := by
  intro S L instL instCharZero f hV hV' H hadm hNormalCrossings2
  refine ⟨?_, ?_⟩
  · rw [S.base_change_structure_map L f, S.base_change_ideal L f, S.base_change_mult L f]
    intro hInst
    exact @adapted_hypersurface_field_map S.base L S.instField instL hV.charZero
      instCharZero S.scheme S.structureMap2 hV.smooth hV.locallyOfFiniteType f hInst S.ideal S.mult H
      (@hadm hV.locallyOfFiniteType)
  · rw [S.base_change_structure_map L f]
    exact @singleton_snc_field_map S.base L S.instField instL S.scheme S.structureMap2
      hV.smooth f H hNormalCrossings2

end CoordinateCoverFieldBaseChange

end SchemeGeometry

end
