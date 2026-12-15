/- Reading edition
Identifies boundary intersection components with images of irreducible components of the
intersection subscheme and establishes closedness, finiteness, smooth-case disjointness
and supports of selected unions.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.SmoothSchemeStalksAndComponents
import R.AdditionalResults.I.IrreducibleComponentsDisjointness
import R.AdditionalResults.G.GenericPointsAndIdealSheafSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem mem_components_iff_maximal {α : Type*}
    [TopologicalSpace α] (s : Set α) :
    s ∈ irreducibleComponents α ↔
      IsIrreducible s ∧ ∀ t : Set α, IsIrreducible t → s ⊆ t → t ⊆ s :=
  ⟨fun h => ⟨h.1, fun _ ht hst => h.2 ht hst⟩, fun h => ⟨h.1, fun t ht hst => h.2 t ht hst⟩⟩

private theorem maximal_iff_closed_embedding_image {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : Topology.IsClosedEmbedding f) {S : Set β}
    (hr : Set.range f = S) (C : Set β) :
    (IsIrreducible C ∧ C ⊆ S ∧ ∀ C' : Set β, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C)
      ↔ ∃ D ∈ irreducibleComponents α, f '' D = C := by
  constructor
  · rintro ⟨hirr, hsub, hmax⟩
    have hCRange : C ⊆ Set.range f := by rw [hr]; exact hsub
    have hImagePre : f '' (f ⁻¹' C) = C := Set.image_preimage_eq_of_subset hCRange
    refine ⟨f ⁻¹' C, (mem_components_iff_maximal _).mpr ⟨?_, ?_⟩, hImagePre⟩
    · exact irreducible_preimage_of_embedding hf.toIsEmbedding hirr hCRange
    · intro t ht htProp x hx
      have hImageIrreducible : IsIrreducible (f '' t) := ht.image f hf.continuous.continuousOn
      have hCSub : C ⊆ f '' t := by
        rw [← hImagePre]
        exact Set.image_mono htProp
      have htS : f '' t ⊆ S := by
        rw [← hr]
        exact Set.image_subset_range _ _
      have heq : f '' t = C := hmax _ hImageIrreducible hCSub htS
      have hmem : f x ∈ C := by
        rw [← heq]
        exact ⟨x, hx, rfl⟩
      exact hmem
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨hDIrr, hDMax⟩ := (mem_components_iff_maximal _).mp hD
    refine ⟨hDIrr.image f hf.continuous.continuousOn, ?_, ?_⟩
    · rw [← hr]
      exact Set.image_subset_range _ _
    · intro C' hC' hDLe2 hS'
      have hCPrimeRange : C' ⊆ Set.range f := by rw [hr]; exact hS'
      have hPreIrr : IsIrreducible (f ⁻¹' C') :=
        irreducible_preimage_of_embedding hf.toIsEmbedding hC' hCPrimeRange
      have hSubsetPreimage : D ⊆ f ⁻¹' C' := fun x hx => hDLe2 ⟨x, hx, rfl⟩
      have h1 : f ⁻¹' C' ⊆ D := hDMax _ hPreIrr hSubsetPreimage
      have h2 : f '' (f ⁻¹' C') = C' := Set.image_preimage_eq_of_subset hCPrimeRange
      apply Set.Subset.antisymm
      · rw [← h2]
        exact Set.image_mono h1
      · exact hDLe2

theorem mem_boundary_components_iff_image {Y : Scheme.{u}}
    (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) (C : Set ↥Y) :
    C ∈ boundaryIntersectionComponents L J ↔
      ∃ D ∈ irreducibleComponents ↥(boundaryIntersectionIdeal L J).subscheme,
        ⇑(boundaryIntersectionIdeal L J).subschemeι '' D = C := by
  have hClosedEmb : Topology.IsClosedEmbedding ⇑(boundaryIntersectionIdeal L J).subschemeι :=
    Scheme.Hom.isClosedEmbedding (boundaryIntersectionIdeal L J).subschemeι
  have hrange : Set.range ⇑(boundaryIntersectionIdeal L J).subschemeι
      = (↑(boundaryIntersectionIdeal L J).support : Set ↥Y) :=
    Scheme.IdealSheafData.range_subschemeι _
  exact maximal_iff_closed_embedding_image hClosedEmb hrange C

theorem isClosed_boundary_component {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (C : Set ↥Y) (hC : C ∈ boundaryIntersectionComponents L J) : IsClosed C := by
  obtain ⟨D, hD, rfl⟩ := (mem_boundary_components_iff_image L J C).mp hC
  exact (Scheme.Hom.isClosedEmbedding (boundaryIntersectionIdeal L J).subschemeι).isClosedMap _
    (isClosed_of_mem_irreducibleComponents _ hD)

theorem finite_boundary_components (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (J : Finset (Fin T.boundary.length)) : (boundaryIntersectionComponents T.boundary J).Finite := by
  have := hT.is_noetherian
  have : TopologicalSpace.NoetherianSpace ↥(boundaryIntersectionIdeal T.boundary J).subscheme := inferInstance
  have h : boundaryIntersectionComponents T.boundary J =
      (fun D => ⇑(boundaryIntersectionIdeal T.boundary J).subschemeι '' D) ''
        irreducibleComponents ↥(boundaryIntersectionIdeal T.boundary J).subscheme := by
    ext C
    rw [mem_boundary_components_iff_image]
    exact Iff.rfl
  rw [h]
  exact Set.Finite.image _ (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ..)

private theorem components_eq_of_smooth_intersection (T : ResolutionProblem.{u})
    (J : Finset (Fin T.boundary.length))
    (hSmooth31 : AlgebraicGeometry.Smooth ((boundaryIntersectionIdeal T.boundary J).subschemeι ≫ T.structureMap2)) :
    ∀ C₁ ∈ irreducibleComponents ↥(boundaryIntersectionIdeal T.boundary J).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(boundaryIntersectionIdeal T.boundary J).subscheme,
        (C₁ ∩ C₂).Nonempty → C₁ = C₂ := by
  have := hSmooth31
  rintro C₁ h₁ C₂ h₂ ⟨x, hx₁, hx₂⟩
  exact components_eq_of_common_point _
    (fun z => domain_stalk_of_smooth_over_field ((boundaryIntersectionIdeal T.boundary J).subschemeι ≫ T.structureMap2) z)
    h₁ h₂ hx₁ hx₂

theorem disjoint_boundary_components (T : ResolutionProblem.{u})
    (J : Finset (Fin T.boundary.length))
    (hSmooth31 : AlgebraicGeometry.Smooth ((boundaryIntersectionIdeal T.boundary J).subschemeι ≫ T.structureMap2))
    (C C' : Set ↥T.scheme) (hC : C ∈ boundaryIntersectionComponents T.boundary J)
    (hC' : C' ∈ boundaryIntersectionComponents T.boundary J) (hNonzero : C ≠ C') : Disjoint C C' := by
  obtain ⟨D, hD, rfl⟩ := (mem_boundary_components_iff_image _ _ _).mp hC
  obtain ⟨D', hD', rfl⟩ := (mem_boundary_components_iff_image _ _ _).mp hC'
  have hinj : Function.Injective ⇑(boundaryIntersectionIdeal T.boundary J).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (boundaryIntersectionIdeal T.boundary J).subschemeι).injective
  rw [Set.disjoint_left]
  rintro x ⟨d, hd, rfl⟩ ⟨d', hd', he⟩
  have hdEq : d' = d := hinj he
  subst hdEq
  have hSubsetPreimage : D = D' :=
    components_eq_of_smooth_intersection T J hSmooth31 D hD D' hD' ⟨d', hd, hd'⟩
  exact hNonzero (by rw [hSubsetPreimage])

theorem isOpen_preimage_component_union (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (J : Finset (Fin T.boundary.length))
    (hSmooth31 : AlgebraicGeometry.Smooth ((boundaryIntersectionIdeal T.boundary J).subschemeι ≫ T.structureMap2))
    (𝒞 : Set (Set ↥T.scheme)) (h𝒞 : 𝒞 ⊆ boundaryIntersectionComponents T.boundary J) :
    IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞) := by
  have := hT.is_noetherian
  have : TopologicalSpace.NoetherianSpace ↥(boundaryIntersectionIdeal T.boundary J).subscheme := inferInstance
  have hinj : Function.Injective ⇑(boundaryIntersectionIdeal T.boundary J).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (boundaryIntersectionIdeal T.boundary J).subschemeι).injective
  have key : ⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞 =
      ⋃₀ {D : Set ↥(boundaryIntersectionIdeal T.boundary J).subscheme |
        D ∈ irreducibleComponents ↥(boundaryIntersectionIdeal T.boundary J).subscheme ∧
          ⇑(boundaryIntersectionIdeal T.boundary J).subschemeι '' D ∈ 𝒞} := by
    apply Set.Subset.antisymm
    · rintro x hx
      obtain ⟨C, hC8, hxC⟩ := hx
      obtain ⟨D, hD, rfl⟩ := (mem_boundary_components_iff_image _ _ _).mp (h𝒞 hC8)
      obtain ⟨d, hd, hde⟩ := hxC
      have hdx : d = x := hinj hde
      subst hdx
      exact ⟨D, ⟨hD, hC8⟩, hd⟩
    · rintro x ⟨D, ⟨hD, hImageMem16⟩, hxD⟩
      exact ⟨⇑(boundaryIntersectionIdeal T.boundary J).subschemeι '' D, hImageMem16, ⟨x, hxD, rfl⟩⟩
  rw [key]
  exact sUnion_components_open_of_disjoint
    (components_eq_of_smooth_intersection T J hSmooth31) (fun D hD => hD.1)

theorem support_componentUnionIdeal (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ boundaryIntersectionComponents T.boundary J)
    (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    (↑(componentUnionIdeal T.boundary J 𝒞 hOpen36).support : Set ↥T.scheme) = ⋃₀ 𝒞 := by
  have := hT.is_noetherian
  have : TopologicalSpace.NoetherianSpace ↥(boundaryIntersectionIdeal T.boundary J).subscheme := inferInstance
  have hqc : QuasiCompact ((componentUnionOpen T.boundary J 𝒞 hOpen36).ι ≫
      (boundaryIntersectionIdeal T.boundary J).subschemeι) := inferInstance
  have hsub : ⋃₀ 𝒞 ⊆ Set.range ⇑(boundaryIntersectionIdeal T.boundary J).subschemeι := by
    rintro x ⟨C, hC, hxC⟩
    obtain ⟨D, hD, rfl⟩ := (mem_boundary_components_iff_image _ _ _).mp (h𝒞 hC)
    obtain ⟨d, hd, rfl⟩ := hxC
    exact ⟨d, rfl⟩
  have h0 : ⇑((componentUnionOpen T.boundary J 𝒞 hOpen36).ι ≫ (boundaryIntersectionIdeal T.boundary J).subschemeι)
      = ⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ∘ ⇑(componentUnionOpen T.boundary J 𝒞 hOpen36).ι := rfl
  have hRangeEq : Set.range ⇑(componentUnionOpen T.boundary J 𝒞 hOpen36).ι
      = ⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞 :=
    Scheme.Opens.range_ι _
  have hrange : Set.range ⇑((componentUnionOpen T.boundary J 𝒞 hOpen36).ι ≫
      (boundaryIntersectionIdeal T.boundary J).subschemeι) = ⋃₀ 𝒞 := by
    rw [h0, Set.range_comp, hRangeEq]
    exact Set.image_preimage_eq_of_subset hsub
  have hfin : 𝒞.Finite := (finite_boundary_components T hT J).subset h𝒞
  have hclosed : IsClosed (⋃₀ 𝒞) := by
    rw [Set.sUnion_eq_biUnion]
    exact hfin.isClosed_biUnion
      (fun C hC => isClosed_boundary_component T.boundary J C (h𝒞 hC))
  have h1 : (↑(componentUnionIdeal T.boundary J 𝒞 hOpen36).support : Set ↥T.scheme)
      = closure (Set.range ⇑((componentUnionOpen T.boundary J 𝒞 hOpen36).ι ≫
          (boundaryIntersectionIdeal T.boundary J).subschemeι)) :=
    Scheme.Hom.support_ker _
  rw [h1, hrange]
  exact hclosed.closure_eq

end SchemeGeometry

end
