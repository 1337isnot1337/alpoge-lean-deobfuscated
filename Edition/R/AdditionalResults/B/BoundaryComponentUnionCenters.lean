/- Reading edition
Shows that unions of irreducible components of boundary intersections are closed and, when
open in the intersection, define smooth centers with normal crossings.
-/

import Mathlib
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.C.ClopenSubschemesAndOpenBlowupRestriction
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.C.CoordinateIdealsAndBoundarySmoothness
import R.AdditionalResults.B.BoundaryIntersectionComponents
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BoundaryComponentUnionCenters

theorem is_closed_boundary_component_union (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ boundaryIntersectionComponents T.boundary J) :
    IsClosed (⋃₀ 𝒞) := by
  classical
  have hfin : 𝒞.Finite := Set.Finite.subset (finite_boundary_components T hT J) h𝒞
  rw [Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion
    (fun C hC => isClosed_boundary_component T.boundary J C (h𝒞 hC))

theorem is_closed_component_union_open (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ boundaryIntersectionComponents T.boundary J)
    (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    IsClosed ((componentUnionOpen T.boundary J 𝒞 hOpen36 : Set ↥(boundaryIntersectionIdeal T.boundary J).subscheme)) := by
  have hK : IsClosed (⋃₀ 𝒞) := is_closed_boundary_component_union T hT J 𝒞 h𝒞
  have h1 : IsOpen ((⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)ᶜ) := by
    rw [← Set.preimage_compl]
    exact ((boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹ᵁ ⟨(⋃₀ 𝒞)ᶜ, hK.isOpen_compl⟩).isOpen
  exact isOpen_compl_iff.mp h1

theorem component_union_ideal_eq_open_ideal (T : ResolutionProblem.{u})
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    componentUnionIdeal T.boundary J 𝒞 hOpen36
      = subschemeOpenIdeal (boundaryIntersectionIdeal T.boundary J) (componentUnionOpen T.boundary J 𝒞 hOpen36) := by
  rw [component_union_ideal_eq_ker, subscheme_open_ideal_eq_ker]

theorem smooth_component_union_center : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ boundaryIntersectionComponents T.boundary J,
        ∀ (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          AlgebraicGeometry.Smooth
            ((componentUnionIdeal T.boundary J 𝒞 hOpen36).subschemeι ≫ T.structureMap2) := by
  intro T hT J 𝒞 h𝒞 hOpen36
  have hBoundarySmooth : AlgebraicGeometry.Smooth ((boundaryIntersectionIdeal T.boundary J).subschemeι ≫ T.structureMap2) :=
    StandardBoundaryProperties.boundary_intersection_smooth T hT J
  rw [component_union_ideal_eq_open_ideal T J 𝒞 hOpen36]
  exact smooth_clopen_subscheme (boundaryIntersectionIdeal T.boundary J)
    (componentUnionOpen T.boundary J 𝒞 hOpen36)
    (is_closed_component_union_open T hT J 𝒞 h𝒞 hOpen36) T.structureMap2

theorem component_union_has_normal_crossings : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ boundaryIntersectionComponents T.boundary J,
        ∀ (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          CenterHasNormalCrossings T.structureMap2 (componentUnionIdeal T.boundary J 𝒞 hOpen36) T.boundary := by
  classical
  intro T hT J 𝒞 h𝒞 hOpen36
  refine center_normal_crossings_of_charts ?_
  intro x hx
  have hComponentUnionClosed : IsClosed
      ((componentUnionOpen T.boundary J 𝒞 hOpen36 : Set ↥(boundaryIntersectionIdeal T.boundary J).subscheme)) :=
    is_closed_component_union_open T hT J 𝒞 h𝒞 hOpen36
  have hce : componentUnionIdeal T.boundary J 𝒞 hOpen36
      = subschemeOpenIdeal (boundaryIntersectionIdeal T.boundary J) (componentUnionOpen T.boundary J 𝒞 hOpen36) :=
    component_union_ideal_eq_open_ideal T J 𝒞 hOpen36
  have hxMemImage : x ∈ ⇑(boundaryIntersectionIdeal T.boundary J).subschemeι.base ''
      ((componentUnionOpen T.boundary J 𝒞 hOpen36 : Set ↥(boundaryIntersectionIdeal T.boundary J).subscheme)) := by
    rw [← subscheme_open_support_eq_image (boundaryIntersectionIdeal T.boundary J)
      (componentUnionOpen T.boundary J 𝒞 hOpen36) hComponentUnionClosed, ← hce]
    exact hx
  obtain ⟨U₁, hxMemUOne, hU₁⟩ := exists_open_preimage_le_of_mem_image (boundaryIntersectionIdeal T.boundary J)
    (componentUnionOpen T.boundary J 𝒞 hOpen36) x hxMemImage
  obtain ⟨U₀, hxMemUZero, m, c₀, a, haInjective, haNoneSpec, haSomeSpec⟩ :=
    (((simple_normal_crossings_iff T.structureMap2 T.boundary).mp hT.hChart8).2 x).exists_adapted_coordinates
  have hxV : x ∈ U₀ ⊓ U₁ := ⟨hxMemUZero, hxMemUOne⟩
  have hxMemSupport : x ∈ ((boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme) := by
    have hxs : x ∈ ⋃₀ 𝒞 := by
      rw [← support_componentUnionIdeal T hT J 𝒞 h𝒞 hOpen36]
      exact hx
    obtain ⟨C, hC, hxC⟩ := hxs
    exact (h𝒞 hC).2.1 hxC
  have hbs : restrictIdeal2 (boundaryIntersectionIdeal T.boundary J) (U₀ ⊓ U₁)
      = ⨆ j ∈ J, restrictIdeal2 (T.boundary.get j) (U₀ ⊓ U₁) :=
    StandardBoundaryProperties.restrict_ideal_finset_iSup (U₀ ⊓ U₁) (fun j => T.boundary.get j) J
  have h4 : restrictIdeal2 (componentUnionIdeal T.boundary J 𝒞 hOpen36) (U₀ ⊓ U₁)
      = restrictIdeal2 (boundaryIntersectionIdeal T.boundary J) (U₀ ⊓ U₁) := by
    rw [hce]
    exact restrict_clopen_ideal_of_preimage_le (boundaryIntersectionIdeal T.boundary J)
      (componentUnionOpen T.boundary J 𝒞 hOpen36) hComponentUnionClosed (U₀ ⊓ U₁)
      (le_trans (Scheme.Hom.preimage_mono _ inf_le_right) hU₁)
  have hJSomeCoord : ∀ j ∈ J, ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    by_cases hn : a (j : ℕ) = none
    · exfalso
      have htop : restrictIdeal2 (T.boundary.get j) (U₀ ⊓ U₁) = ⊤ :=
        restrict_ideal_top_of_le (T.boundary.get j) inf_le_left
          (haNoneSpec (j : ℕ) j.isLt hn)
      have hle : restrictIdeal2 (T.boundary.get j) (U₀ ⊓ U₁)
          ≤ ⨆ i ∈ J, restrictIdeal2 (T.boundary.get i) (U₀ ⊓ U₁) :=
        le_iSup₂ (f := fun (i : Fin T.boundary.length) (_ : i ∈ J) =>
          restrictIdeal2 (T.boundary.get i) (U₀ ⊓ U₁)) j hj
      rw [htop] at hle
      have hRestrictTop : restrictIdeal2 (boundaryIntersectionIdeal T.boundary J) (U₀ ⊓ U₁) = ⊤ :=
        hbs.trans (top_le_iff.mp hle)
      exact Scheme.IdealSheafData.not_mem_support_of_comap_eq_top (boundaryIntersectionIdeal T.boundary J)
        hRestrictTop hxV hxMemSupport
    · exact Option.ne_none_iff_exists'.mp hn
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin m), ∀ t : Fin m, t ∈ S ↔ ∃ j ∈ J, a (j : ℕ) = some t :=
    ⟨Finset.univ.filter (fun t => ∃ j ∈ J, a (j : ℕ) = some t), by intro t; simp⟩
  have key : ∀ j ∈ J, ∃ t : Fin m, t ∈ S ∧
      restrictIdeal2 (T.boundary.get j) (U₀ ⊓ U₁)
        = (c₀.restrict2 (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).coordinateIdeal {t} := by
    intro j hj
    obtain ⟨t, hat⟩ := hJSomeCoord j hj
    exact ⟨t, (hS t).mpr ⟨j, hj, hat⟩,
      restrict_coordinate_ideal_of_le inf_le_left c₀ (T.boundary.get j) {t}
        (haSomeSpec (j : ℕ) j.isLt t hat)⟩
  have hSCoordWitness : ∀ t ∈ S, ∃ j ∈ J,
      (c₀.restrict2 (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).coordinateIdeal {t}
        = restrictIdeal2 (T.boundary.get j) (U₀ ⊓ U₁) := by
    intro t ht
    obtain ⟨j, hj, hat⟩ := (hS t).mp ht
    exact ⟨j, hj, (restrict_coordinate_ideal_of_le inf_le_left c₀ (T.boundary.get j) {t}
      (haSomeSpec (j : ℕ) j.isLt t hat)).symm⟩
  refine ⟨U₀ ⊓ U₁, hxV, m, c₀.restrict2 (inf_le_left : U₀ ⊓ U₁ ≤ U₀), a, S, haInjective, ?_, ?_, ?_⟩
  · intro i hi haiNone
    exact restrict_ideal_top_of_le _ inf_le_left (haNoneSpec i hi haiNone)
  · intro i hi t haiSome
    exact restrict_coordinate_ideal_of_le inf_le_left c₀ _ {t} (haSomeSpec i hi t haiSome)
  · rw [h4, hbs, StandardBoundaryProperties.coordinate_ideal_eq_iSup T.structureMap2 (U₀ ⊓ U₁) m
      (c₀.restrict2 (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) S]
    refine le_antisymm (iSup₂_le ?_) (iSup₂_le ?_)
    · intro j hj
      obtain ⟨t, htS, heq⟩ := key j hj
      rw [heq]
      exact le_iSup₂ (f := fun (t : Fin m) (_ : t ∈ S) =>
        (c₀.restrict2 (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).coordinateIdeal {t}) t htS
    · intro t ht
      obtain ⟨j, hj, heq⟩ := hSCoordWitness t ht
      rw [heq]
      exact le_iSup₂ (f := fun (j : Fin T.boundary.length) (_ : j ∈ J) =>
        restrictIdeal2 (T.boundary.get j) (U₀ ⊓ U₁)) j hj

end BoundaryComponentUnionCenters

end SchemeGeometry

end
