/- Reading edition
Uses irreducibility of connected boundary components to show that their selected ideals
commute with smooth pullback and extension of the base field.
-/

import Mathlib
import R.AdditionalResults.C.ClopenSubschemesAndOpenBlowupRestriction
import R.AdditionalResults.F.FlatPullbackOfOpenSubschemeIdeal
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.D.DerivativeIdealsUnderFieldExtension
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryComponentCentersInOrderLoci
import R.AdditionalResults.S.SmoothBoundaryComponentPullback
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.B.BoundaryRestrictionDimensionDescent
import R.AdditionalResults.S.StandardBoundaryProblemOfUnitIdeal
import R.AdditionalResults.B.BasicMorphismAxiomVerifications
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.SmoothSchemeComponentsDisjoint
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem boundary_connectedComponent_irreducible (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (j : ℕ) (hj : j < T.boundary.length) (z : ↥(T.boundary.get ⟨j, hj⟩).subscheme) :
    IsIrreducible (connectedComponent z) := by
  have : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    noetherian_space_boundary_subscheme T hV j hj
  have hBoundaryProp : IsSmoothEffectiveCartierDivisor T.structureMap2 (T.boundary.get ⟨j, hj⟩) :=
    boundary_entry_smooth_cartier T hV j hj
  have hSmooth : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) :=
    ((smooth_effective_cartier_divisor_iff T.structureMap2 (T.boundary.get ⟨j, hj⟩)).mp hBoundaryProp).2
  have hsep := smooth_components_disjoint T.base (T.boundary.get ⟨j, hj⟩).subscheme
    ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) hSmooth
  have h1 : connectedComponent z ⊆ irreducibleComponent z :=
    connectedComponent_subset_of_disjoint hsep
      (irreducibleComponent_mem_irreducibleComponents z) mem_irreducibleComponent
  have h2 : irreducibleComponent z ⊆ connectedComponent z :=
    (isIrreducible_irreducibleComponent (x := z)).2.isPreconnected.subset_connectedComponent
      mem_irreducibleComponent
  have he : connectedComponent z = irreducibleComponent z := Set.Subset.antisymm h1 h2
  rw [he]
  exact isIrreducible_irreducibleComponent

theorem component_open_ideal_comap_of_flat {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (D : X.IdealSheafData) (A : Set X) (hA : IsClosed A)
    (hirr : ∀ w : ↥D.subscheme, IsIrreducible (connectedComponent w))
    (hN : TopologicalSpace.NoetherianSpace ↥D.subscheme)
    (hN' : TopologicalSpace.NoetherianSpace ↥(D.comap g).subscheme)
    (hopen : IsOpen {w : ↥D.subscheme | connectedComponent w ⊆ ⇑D.subschemeι.base ⁻¹' A})
    (hOpen3 : IsOpen {w : ↥(D.comap g).subscheme |
      connectedComponent w ⊆ ⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)}) :
    subschemeOpenIdeal (D.comap g)
        ⟨{w : ↥(D.comap g).subscheme |
            connectedComponent w ⊆ ⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)}, hOpen3⟩ =
      (subschemeOpenIdeal D
        ⟨{w : ↥D.subscheme | connectedComponent w ⊆ ⇑D.subschemeι.base ⁻¹' A}, hopen⟩).comap g := by
  have := hN
  have := hN'
  exact openSubschemeIdeal_comap_flat g D A hA ⟨_, hopen⟩ ⟨_, hOpen3⟩ rfl rfl
    (TopologicalSpace.NoetherianSpace.is_closed_connected_component_subset ↥D.subscheme
      (⇑D.subschemeι.base ⁻¹' A))
    (TopologicalSpace.NoetherianSpace.is_closed_connected_component_subset
      ↥(D.comap g).subscheme
      (⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A))) hirr

private theorem get_boundary_map_comap {X Y : Scheme.{u}} (g : Y ⟶ X) (E : List X.IdealSheafData)
    (F : List Y.IdealSheafData) (hF : F = E.map (fun D => D.comap g)) (j : ℕ)
    (hj : j < E.length) (hj' : j < F.length) :
    F.get ⟨j, hj'⟩ = (E.get ⟨j, hj⟩).comap g := by
  subst hF
  simp [List.get_eq_getElem]

private theorem boundary_component_comap_of_flat (T T' : ResolutionProblem.{u}) (hV : T.Valid3)
    (hV' : T'.Valid3) (g : T'.scheme ⟶ T.scheme) (hFlat3 : AlgebraicGeometry.Flat g) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < T'.boundary.length)
    (hD : T'.boundary.get ⟨j, hj'⟩ = (T.boundary.get ⟨j, hj⟩).comap g)
    (hcs : orderLocus T'.ideal T'.mult = ⇑g.base ⁻¹' orderLocus T.ideal T.mult)
    (hClosed4 : IsClosed (orderLocus T.ideal T.mult)) :
    BoundaryStepCompatibility.boundaryComponentIdeal T' j hj' = (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).comap g := by
  have := hFlat3
  have hopen := is_open_boundary_components_standard T hV j hj
  have hOpen3 := is_open_boundary_components_standard T' hV' j hj'
  have hirr : ∀ w : ↥(T.boundary.get ⟨j, hj⟩).subscheme, IsIrreducible (connectedComponent w) :=
    fun w => boundary_connectedComponent_irreducible T hV j hj w
  have hN : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    noetherian_space_boundary_subscheme T hV j hj
  have hN' : TopologicalSpace.NoetherianSpace ↥(T'.boundary.get ⟨j, hj'⟩).subscheme :=
    noetherian_space_boundary_subscheme T' hV' j hj'
  have key : ∀ (D' : T'.scheme.IdealSheafData), D' = (T.boundary.get ⟨j, hj⟩).comap g →
      ∀ (S' : Set ↥D'.subscheme),
        S' = {w : ↥D'.subscheme | connectedComponent w ⊆
            ⇑D'.subschemeι.base ⁻¹' (⇑g.base ⁻¹' orderLocus T.ideal T.mult)} →
        ∀ (hOpen35 : IsOpen S'), TopologicalSpace.NoetherianSpace ↥D'.subscheme →
          subschemeOpenIdeal D' ⟨S', hOpen35⟩ =
            (subschemeOpenIdeal (T.boundary.get ⟨j, hj⟩) ⟨boundaryComponentsInOrderLocus2 T j hj, hopen⟩).comap g := by
    rintro D' rfl S' rfl hOpen35 hNN
    exact component_open_ideal_comap_of_flat g (T.boundary.get ⟨j, hj⟩)
      (orderLocus T.ideal T.mult) hClosed4 hirr hN hNN hopen hOpen35
  have hLocusEq : boundaryComponentsInOrderLocus2 T' j hj' =
      {w : ↥(T'.boundary.get ⟨j, hj'⟩).subscheme | connectedComponent w ⊆
        ⇑(T'.boundary.get ⟨j, hj'⟩).subschemeι.base ⁻¹'
          (⇑g.base ⁻¹' orderLocus T.ideal T.mult)} :=
    congrArg (fun A : Set ↥T'.scheme =>
      {w : ↥(T'.boundary.get ⟨j, hj'⟩).subscheme | connectedComponent w ⊆
        ⇑(T'.boundary.get ⟨j, hj'⟩).subschemeι.base ⁻¹' A}) hcs
  rw [boundary_component_ideal_of_open2 T j hj hopen, boundary_component_ideal_of_open2 T' j hj' hOpen3]
  exact key _ hD _ hLocusEq hOpen3 hN'

theorem boundary_component_smooth_pullback (T : ResolutionProblem.{u}) (hV : T.Valid3) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.structureMap2 = q) (hV' : (T.pullbackAlong Y q h).Valid3) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < (T.pullbackAlong Y q h).boundary.length) :
    BoundaryStepCompatibility.boundaryComponentIdeal (T.pullbackAlong Y q h) j hj' =
      (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).comap h := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.structureMap2 := hV.smooth
  have hfl : AlgebraicGeometry.Flat h := inferInstance
  have hD : (T.pullbackAlong Y q h).boundary.get ⟨j, hj'⟩ =
      (T.boundary.get ⟨j, hj⟩).comap h :=
    get_boundary_map_comap h T.boundary (T.pullbackAlong Y q h).boundary
      (ResolutionProblem.pullback_along_boundary T Y q h) j hj hj'
  have hcs : orderLocus (T.pullbackAlong Y q h).ideal (T.pullbackAlong Y q h).mult =
      ⇑h.base ⁻¹' orderLocus T.ideal T.mult :=
    BoundaryStepCompatibility.order_locus_comap_of_smooth T hV Y q h hq T.mult
  have hClosed4 : IsClosed (orderLocus T.ideal T.mult) :=
    is_closed_order_locus T.base T.structureMap2 T.ideal T.mult
  exact boundary_component_comap_of_flat T (T.pullbackAlong Y q h) hV hV' h hfl j hj hj' hD hcs hClosed4

theorem boundary_component_base_change (T : ResolutionProblem.{u}) (hV : T.Valid3) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) (hV' : (T.baseChange2 L f).Valid3) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < (T.baseChange2 L f).boundary.length) :
    BoundaryStepCompatibility.boundaryComponentIdeal (T.baseChange2 L f) j hj' =
      (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).comap
        (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.structureMap2 := hV.smooth
  have hfl : AlgebraicGeometry.Flat (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) :=
    flat_field_base_change_proj T L f
  have hD : (T.baseChange2 L f).boundary.get ⟨j, hj'⟩ =
      (T.boundary.get ⟨j, hj⟩).comap (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) :=
    get_boundary_map_comap (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) T.boundary
      (T.baseChange2 L f).boundary (ResolutionProblem.base_change_boundary T L f) j hj hj'
  have hcs : orderLocus (T.baseChange2 L f).ideal (T.baseChange2 L f).mult =
      ⇑(pullback.fst T.structureMap2 (fieldSpecMap T.base L f)).base ⁻¹'
        orderLocus T.ideal T.mult :=
    order_locus_field_base_change T.structureMap2 (CommRingCat.ofHom f) T.ideal T.mult
  have hClosed4 : IsClosed (orderLocus T.ideal T.mult) :=
    is_closed_order_locus T.base T.structureMap2 T.ideal T.mult
  exact boundary_component_comap_of_flat T (T.baseChange2 L f) hV hV'
    (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) hfl j hj hj' hD hcs hClosed4

end SchemeGeometry

end
