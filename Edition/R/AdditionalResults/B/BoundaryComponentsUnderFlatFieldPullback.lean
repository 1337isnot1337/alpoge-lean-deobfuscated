/- Reading edition
Studies irreducible components of boundary intersections under a flat pullback to a scheme
over another field, matching components and generic points, and shows the associated
component ideals commute with comap.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IrreducibleComponentPreimagesUnderFlatMaps
import R.AdditionalResults.C.ComponentAvoidanceUnderFlatPullback
import R.AdditionalResults.K.KernelIdealSheafFlatBaseChange
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.E.EmbeddedSequenceBlowupAssembly

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem iSup_finset_comap {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} (s : Finset ι)
    (F : ι → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h1 : (⨆ i ∈ (∅ : Finset ι), F i) = ⊥ := by simp
    have h2 : (⨆ i ∈ (∅ : Finset ι), (F i).comap f) = ⊥ := by simp
    rw [h1, h2]
    rw [Scheme.IdealSheafData.comap_bot]
  · intro a t _ ih
    rw [Finset.iSup_insert, Finset.iSup_insert,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_sup, ih]

private theorem iSup_fin_comap {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (s : Finset (Fin n)) (F : Fin n → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f :=
  (Scheme.IdealSheafData.map_gc f).l_iSup₂

private theorem fieldPullback_boundary_get (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin T.boundary.length) :
    (T.pullbackOverField Y k' q g).boundary.get (fieldPullbackBoundaryIndex T Y k' q g j)
      = (T.boundary.get j).comap g := by
  have h : (T.pullbackOverField Y k' q g).boundary.get (fieldPullbackBoundaryIndex T Y k' q g j)
      = (T.boundary.map fun D => D.comap g).get
          (Fin.cast (ResolutionProblem.pullback_over_field_boundary_length T Y k' q g).symm j) := rfl
  rw [h]
  simp only [List.get_eq_getElem, List.getElem_map]
  rfl

theorem boundaryIntersectionIdeal_fieldPullback (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    boundaryIntersectionIdeal (T.pullbackOverField Y k' q g).boundary (J.image (fieldPullbackBoundaryIndex T Y k' q g)) =
      (boundaryIntersectionIdeal T.boundary J).comap g := by
  rw [boundary_intersection_ideal_eq, boundary_intersection_ideal_eq, iSup_fin_comap]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j' => iSup_le fun hj' => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [fieldPullback_boundary_get]
    exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  · refine iSup_le fun j => iSup_le fun hj => ?_
    rw [← fieldPullback_boundary_get T Y k' q g j]
    exact le_iSup_of_le (fieldPullbackBoundaryIndex T Y k' q g j)
      (le_iSup_of_le (Finset.mem_image_of_mem _ hj) le_rfl)

theorem boundaryIntersection_support_fieldPullback (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    (↑(boundaryIntersectionIdeal (T.pullbackOverField Y k' q g).boundary
          (J.image (fieldPullbackBoundaryIndex T Y k' q g))).support :
        Set ↥(T.pullbackOverField Y k' q g).scheme) =
      ⇑g ⁻¹' (↑(boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme) := by
  have h : boundaryIntersectionIdeal (T.pullbackOverField Y k' q g).boundary (J.image (fieldPullbackBoundaryIndex T Y k' q g))
      = (boundaryIntersectionIdeal T.boundary J).comap g := boundaryIntersectionIdeal_fieldPullback T Y k' q g J
  have h2 : (↑((boundaryIntersectionIdeal T.boundary J).comap g).support : Set ↥Y)
      = ⇑g ⁻¹' (↑(boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    support_comap_eq_preimage2 g (boundaryIntersectionIdeal T.boundary J)
  rw [h]
  exact h2

theorem mem_components_fieldPullback_iff (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y) :
    C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary (J.image (fieldPullbackBoundaryIndex T Y k' q g)) ↔
      IsIrreducibleComponentOf C' (⇑g ⁻¹' (↑(boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme)) := by
  have h1 := mem_boundary_components_iff (T.pullbackOverField Y k' q g).boundary
      (J.image (fieldPullbackBoundaryIndex T Y k' q g)) C'
  rw [boundaryIntersection_support_fieldPullback T Y k' q g J] at h1
  exact h1

theorem IsIrreducibleComponentOf.is_closed {Y : Scheme.{u}} {C S : Set ↥Y} (h : IsIrreducibleComponentOf C S)
    (hS : IsClosed S) : IsClosed C := by
  have h' : IsIrreducible C ∧ C ⊆ S ∧
      ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C := h
  obtain ⟨hirr, hCS, hmax⟩ := h'
  have hClosed4 : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hCS)
  exact closure_eq_iff_isClosed.mp hClosed4

theorem IsIrreducibleComponentOf.exists_generic_point6 {Y : Scheme.{u}} {C S : Set ↥Y}
    (h : IsIrreducibleComponentOf C S) (hS : IsClosed S) :
    ∃ ξ : ↥Y, IsGenericPoint ξ C := by
  obtain ⟨hirr, hsub, hmax⟩ := h
  have hClosed4 : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hsub)
  have hClosedC : IsClosed C := closure_eq_iff_isClosed.mp hClosed4
  exact QuasiSober.sober hirr hClosedC

private theorem isPreirreducible_sUnion_chain {α : Type u} [TopologicalSpace α]
    (c : Set (Set α)) (hcc : IsChain (· ⊆ ·) c)
    (hirr : ∀ t ∈ c, IsPreirreducible t) : IsPreirreducible (⋃₀ c) := by
  intro u v hu hv huNonempty hvNonempty
  obtain ⟨x, hxU, hxu⟩ := huNonempty
  obtain ⟨y, hyU, hyv⟩ := hvNonempty
  obtain ⟨t₁, hFirstMem2, hxMemFirst⟩ := Set.mem_sUnion.mp hxU
  obtain ⟨t₂, htMem, hyMemSecond⟩ := Set.mem_sUnion.mp hyU
  rcases eq_or_ne t₁ t₂ with rfl | hNonzero
  · obtain ⟨z, hzt, hzInter⟩ := hirr t₁ hFirstMem2 u v hu hv ⟨x, hxMemFirst, hxu⟩ ⟨y, hyMemSecond, hyv⟩
    exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, hFirstMem2, hzt⟩, hzInter⟩
  · rcases hcc hFirstMem2 htMem hNonzero with h | h
    · obtain ⟨z, hzt, hzInter⟩ := hirr t₂ htMem u v hu hv ⟨x, h hxMemFirst, hxu⟩ ⟨y, hyMemSecond, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₂, htMem, hzt⟩, hzInter⟩
    · obtain ⟨z, hzt, hzInter⟩ := hirr t₁ hFirstMem2 u v hu hv ⟨x, hxMemFirst, hxu⟩ ⟨y, h hyMemSecond, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, hFirstMem2, hzt⟩, hzInter⟩

theorem exists_component_containing {Y : Scheme.{u}} (S A : Set ↥Y) (hA : IsIrreducible A)
    (hASubset3 : A ⊆ S) :
    ∃ C : Set ↥Y, IsIrreducibleComponentOf C S ∧ A ⊆ C := by
  have hchain : ∀ c ⊆ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ ub ∈ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hcc hcNonempty
    obtain ⟨t, htc⟩ := hcNonempty
    have hNonzero : (⋃₀ c).Nonempty := by
      obtain ⟨x, hx⟩ := (hc htc).1.1
      exact ⟨x, Set.mem_sUnion.mpr ⟨t, htc, hx⟩⟩
    refine ⟨⋃₀ c, ⟨⟨hNonzero, isPreirreducible_sUnion_chain c hcc
        fun s hs => (hc hs).1.2⟩, Set.sUnion_subset fun s hs => (hc hs).2⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
  obtain ⟨C, hAC, hmax⟩ :=
    zorn_subset_nonempty {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S} hchain A ⟨hA, hASubset3⟩
  have hmem : IsIrreducible C ∧ C ⊆ S := hmax.1
  refine ⟨C, ⟨hmem.1, hmem.2, ?_⟩, hAC⟩
  intro C' hC' hCSubCPrime hCPrimeSub
  exact subset_antisymm (hmax.2 ⟨hC', hCPrimeSub⟩ hCSubCPrime) hCSubCPrime

theorem IsIrreducibleComponentOf.component_and_maps_to_of_generalizing {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C' : Set ↥Y}
    (hC' : IsIrreducibleComponentOf C' (⇑g ⁻¹' S)) {genericPoint5 : ↥Y} (hGenericPoint6 : IsGenericPoint genericPoint5 C') :
    IsIrreducibleComponentOf (closure {g genericPoint5}) S ∧ Set.MapsTo (⇑g) C' (closure {g genericPoint5}) := by
  have hComponentSpec4 : IsIrreducible C' ∧ C' ⊆ ⇑g ⁻¹' S ∧
      ∀ D : Set ↥Y, IsIrreducible D → C' ⊆ D → D ⊆ ⇑g ⁻¹' S → D = C' := hC'
  obtain ⟨-, hsub, hmax⟩ := hComponentSpec4
  have hGenericClosureEq : closure ({genericPoint5} : Set ↥Y) = C' := hGenericPoint6
  have hcont : Continuous (fun y : ↥Y => g y) := g.continuous
  have hMapsClosure : ∀ z w : ↥Y, z ∈ closure ({w} : Set ↥Y) → g z ∈ closure ({g w} : Set ↥X) := by
    intro z w hz
    have h2 : (fun y : ↥Y => g y) '' closure ({w} : Set ↥Y)
        ⊆ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) :=
      image_closure_subset_closure_image hcont
    have h3 : g z ∈ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) := h2 ⟨z, hz, rfl⟩
    rwa [Set.image_singleton] at h3
  have hGenericMemComponent : genericPoint5 ∈ C' := by
    rw [← hGenericClosureEq]
    exact subset_closure rfl
  have hgMemS : g genericPoint5 ∈ S := hsub hGenericMemComponent
  have hClosureSubS : closure ({g genericPoint5} : Set ↥X) ⊆ S :=
    hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hgMemS)
  have hClosureIrred : IsIrreducible (closure ({g genericPoint5} : Set ↥X)) := isIrreducible_singleton.closure
  have hmaps : Set.MapsTo (⇑g) C' (closure ({g genericPoint5} : Set ↥X)) := by
    intro y hy
    refine hMapsClosure y genericPoint5 ?_
    rw [hGenericClosureEq]
    exact hy
  have hClosureIrredSub : IsIrreducible (closure ({g genericPoint5} : Set ↥X)) ∧
      closure ({g genericPoint5} : Set ↥X) ⊆ S ∧
      ∀ E : Set ↥X, IsIrreducible E → closure ({g genericPoint5} : Set ↥X) ⊆ E → E ⊆ S →
        E = closure ({g genericPoint5} : Set ↥X) := by
    refine ⟨hClosureIrred, hClosureSubS, ?_⟩
    intro E hE hDE hESub
    obtain ⟨η, hη⟩ := QuasiSober.sober hE.closure (isClosed_closure (s := E))
    have hClosureEta : closure ({η} : Set ↥X) = closure E := hη
    have hImageMemE : g genericPoint5 ∈ E := hDE (subset_closure rfl)
    have hEtaSpec : (η : ↥X) ⤳ g genericPoint5 := by
      refine specializes_iff_mem_closure.mpr ?_
      rw [hClosureEta]
      exact subset_closure hImageMemE
    obtain ⟨etaLift, hspec, hLiftEq⟩ := hg hEtaSpec
    have hgLiftEq : g etaLift = η := hLiftEq
    have hMemClosureLift : genericPoint5 ∈ closure ({etaLift} : Set ↥Y) := specializes_iff_mem_closure.mp hspec
    have hClosureESubset : closure E ⊆ S := hS.closure_subset_iff.mpr hESub
    have hCSubset2 : closure ({etaLift} : Set ↥Y) ⊆ ⇑g ⁻¹' S := by
      intro z hz
      have h3 : g z ∈ closure ({g etaLift} : Set ↥X) := hMapsClosure z etaLift hz
      rw [hgLiftEq, hClosureEta] at h3
      exact hClosureESubset h3
    have hCPrimeSubClosure : C' ⊆ closure ({etaLift} : Set ↥Y) := by
      rw [← hGenericClosureEq]
      exact closure_minimal (Set.singleton_subset_iff.mpr hMemClosureLift) isClosed_closure
    have heq : closure ({etaLift} : Set ↥Y) = C' :=
      hmax (closure ({etaLift} : Set ↥Y)) isIrreducible_singleton.closure hCPrimeSubClosure hCSubset2
    have hLiftMemComponent : etaLift ∈ C' := by
      rw [← heq]
      exact subset_closure rfl
    have hEtaMemClosure : η ∈ closure ({g genericPoint5} : Set ↥X) := by
      have h4 := hmaps hLiftMemComponent
      rwa [hgLiftEq] at h4
    have hClosureESub : closure E ⊆ closure ({g genericPoint5} : Set ↥X) := by
      rw [← hClosureEta]
      exact closure_minimal (Set.singleton_subset_iff.mpr hEtaMemClosure) isClosed_closure
    exact Set.Subset.antisymm (Set.Subset.trans subset_closure hClosureESub) hDE
  exact ⟨hClosureIrredSub, hmaps⟩

theorem exists_component_preimage_over {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C : Set ↥X}
    (hC : IsIrreducibleComponentOf C S) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' : Set ↥Y, IsIrreducibleComponentOf C' (⇑g ⁻¹' S) ∧ y ∈ C' ∧ Set.MapsTo (⇑g) C' C ∧
      ∀ (genericPoint5 : ↥Y) (ξ : ↥X), IsGenericPoint genericPoint5 C' → IsGenericPoint ξ C → g genericPoint5 = ξ := by
  classical
  have hcont : Continuous (⇑g : ↥Y → ↥X) := g.continuous
  have hClosedPreimage : IsClosed (⇑g ⁻¹' S) := IsClosed.preimage hcont hS
  obtain ⟨ξ, hξ⟩ := IsIrreducibleComponentOf.exists_generic_point6 hC hS
  have hClosureXi2 : closure ({ξ} : Set ↥X) = C := hξ
  obtain ⟨-, hCS, hCMax⟩ := hC
  have hgyMemClosure : g y ∈ closure ({ξ} : Set ↥X) := by
    rw [hClosureXi2]; exact hy
  have hspec : ξ ⤳ g y := specializes_iff_mem_closure.mpr hgyMemClosure
  obtain ⟨y₀, hyLiftSpec, hyLiftEq⟩ := hg hspec
  have hMapLiftEq : g y₀ = ξ := hyLiftEq
  have hyMemClosure : y ∈ closure ({y₀} : Set ↥Y) := specializes_iff_mem_closure.mp hyLiftSpec
  have hxiMemC : ξ ∈ C := by
    have h0 : ξ ∈ ({ξ} : Set ↥X) := Set.mem_singleton_iff.mpr rfl
    have h1 := subset_closure h0
    rwa [hClosureXi2] at h1
  have hyMemPreimage : y₀ ∈ ⇑g ⁻¹' S := by
    have h2 : g y₀ ∈ S := by rw [hMapLiftEq]; exact hCS hxiMemC
    exact h2
  have hsub : closure ({y₀} : Set ↥Y) ⊆ ⇑g ⁻¹' S :=
    closure_minimal (Set.singleton_subset_iff.mpr hyMemPreimage) hClosedPreimage
  obtain ⟨C', hC', hClosureSubCPrime⟩ :=
    exists_component_containing (⇑g ⁻¹' S) (closure ({y₀} : Set ↥Y))
      (IsIrreducible.closure isIrreducible_singleton) hsub
  have hyZeroMemComponent : y₀ ∈ C' := by
    have h3 : y₀ ∈ ({y₀} : Set ↥Y) := Set.mem_singleton_iff.mpr rfl
    exact hClosureSubCPrime (subset_closure h3)
  have key : ∀ ζ : ↥Y, IsGenericPoint ζ C' → closure ({g ζ} : Set ↥X) = C := by
    intro ζ hζ
    obtain ⟨hcomp, -⟩ := IsIrreducibleComponentOf.component_and_maps_to_of_generalizing g hg hS hC' hζ
    obtain ⟨hIrred, hCSubset2, -⟩ := hcomp
    have hClosureZeta : closure ({ζ} : Set ↥Y) = C' := hζ
    have h4 : y₀ ∈ closure ({ζ} : Set ↥Y) := by rw [hClosureZeta]; exact hyZeroMemComponent
    have hgMemClosureImg := image_closure_subset_closure_image hcont (Set.mem_image_of_mem (⇑g) h4)
    rw [Set.image_singleton] at hgMemClosureImg
    rw [hMapLiftEq] at hgMemClosureImg
    have hCSubClosure : C ⊆ closure ({g ζ} : Set ↥X) := by
      rw [← hClosureXi2]
      exact closure_minimal (Set.singleton_subset_iff.mpr hgMemClosureImg) isClosed_closure
    exact hCMax (closure ({g ζ} : Set ↥X)) hIrred hCSubClosure hCSubset2
  obtain ⟨hCompFst, hCompSnd⟩ := IsIrreducibleComponentOf.exists_generic_point6 hC' hClosedPreimage
  have hMapsToComponent : Set.MapsTo (⇑g) C' C := by
    have h7 := (IsIrreducibleComponentOf.component_and_maps_to_of_generalizing g hg hS hC' hCompSnd).2
    rwa [key hCompFst hCompSnd] at h7
  refine ⟨C', hC', hClosureSubCPrime hyMemClosure, hMapsToComponent, ?_⟩
  intro ζ ξ₂ hZetaGen hXiGen
  have hClosureGZeta : closure ({g ζ} : Set ↥X) = C := key ζ hZetaGen
  have hClosureXi : closure ({ξ₂} : Set ↥X) = C := hXiGen
  have hm1 : g ζ ∈ closure ({ξ₂} : Set ↥X) := by
    rw [hClosureXi, ← hClosureGZeta]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  have hXiMemClosure : ξ₂ ∈ closure ({g ζ} : Set ↥X) := by
    rw [hClosureGZeta, ← hClosureXi]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  exact ((specializes_iff_mem_closure.mpr hXiMemClosure).antisymm
    (specializes_iff_mem_closure.mpr hm1)).eq

private theorem exists_subscheme_comap_pullback {X Y : Scheme.{u}} (W : X.IdealSheafData)
    (g : Y ⟶ X) :
    ∃ c : (W.comap g).subscheme ⟶ W.subscheme,
      IsPullback c (W.comap g).subschemeι W.subschemeι g := by
  obtain ⟨e, he⟩ : ∃ e : (W.comap g).subscheme ≅ Limits.pullback g W.subschemeι,
      e.hom ≫ Limits.pullback.fst g W.subschemeι = (W.comap g).subschemeι :=
    ⟨W.comapIso g, W.comapIso_hom_fst g⟩
  refine ⟨e.hom ≫ Limits.pullback.snd g W.subschemeι, ?_⟩
  have hsq : (W.comap g).subschemeι ≫ g
      = (e.hom ≫ Limits.pullback.snd g W.subschemeι) ≫ W.subschemeι := by
    rw [← he]
    simp only [Category.assoc, Limits.pullback.condition]
  exact (IsPullback.of_iso_pullback ⟨hsq⟩ e he rfl).flip

def subschemeComapMap2 {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    (W.comap g).subscheme ⟶ W.subscheme :=
  (exists_subscheme_comap_pullback W g).choose

theorem subschemeComapMap_isPullback {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    IsPullback (subschemeComapMap2 W g) (W.comap g).subschemeι W.subschemeι g :=
  (exists_subscheme_comap_pullback W g).choose_spec

theorem subschemeComapMap_comp {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    subschemeComapMap2 W g ≫ W.subschemeι = (W.comap g).subschemeι ≫ g :=
  (subschemeComapMap_isPullback W g).w

theorem component_fieldPullback_maps_to (T : ResolutionProblem.{u}) (_hT : T.Valid3)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hStandardPullback : (T.pullbackOverField Y k' q g).Valid3)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y)
    (hC' : C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
      (J.image (fieldPullbackBoundaryIndex T Y k' q g))) :
    ∃ C ∈ boundaryIntersectionComponents T.boundary J,
      Set.MapsTo (⇑g) C' C ∧
        ∀ (genericPoint5 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint genericPoint5 C' → IsGenericPoint ξ C → g genericPoint5 = ξ := by
  have hg : GeneralizingMap (fun y : ↥Y => g y) :=
    AlgebraicGeometry.Flat.generalizingMap (f := g)
  have hS : IsClosed (↑(boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    (boundaryIntersectionIdeal T.boundary J).support.2
  have hcomp : IsIrreducibleComponentOf C'
      (⇑g ⁻¹' (↑(boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme)) :=
    (mem_components_fieldPullback_iff T Y k' q g J C').mp hC'
  have hS' : IsClosed (⇑g ⁻¹' (↑(boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme)) :=
    hS.preimage g.continuous
  obtain ⟨genericPt2, hGeneric11⟩ := IsIrreducibleComponentOf.exists_generic_point6 hcomp hS'
  obtain ⟨hComp, hmaps⟩ := IsIrreducibleComponentOf.component_and_maps_to_of_generalizing g hg hS hcomp hGeneric11
  refine ⟨closure ({g genericPt2} : Set ↥T.scheme),
    (mem_boundary_components_iff T.boundary J (closure ({g genericPt2} : Set ↥T.scheme))).mpr hComp, hmaps, ?_⟩
  intro genericPoint5 ξ hGenericPoint6 hξ
  have h1 : genericPoint5 = genericPt2 := hGenericPoint6.eq hGeneric11
  have h2 : IsGenericPoint (g genericPt2) (closure ({g genericPt2} : Set ↥T.scheme)) := rfl
  rw [h1]
  exact h2.eq hξ

theorem exists_component_fieldPullback_over (T : ResolutionProblem.{u}) (_hT : T.Valid3)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hStandardPullback : (T.pullbackOverField Y k' q g).Valid3)
    (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme)
    (hC : C ∈ boundaryIntersectionComponents T.boundary J) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
        (J.image (fieldPullbackBoundaryIndex T Y k' q g)),
      y ∈ C' ∧
        ∀ (genericPoint5 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint genericPoint5 C' → IsGenericPoint ξ C → g genericPoint5 = ξ := by
  classical
  have hg : GeneralizingMap (fun z : ↥Y => g z) := by
    apply AlgebraicGeometry.Flat.generalizingMap
  have hS : IsClosed (↑(boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    (boundaryIntersectionIdeal T.boundary J).support.2
  have hCompC : IsIrreducibleComponentOf C (↑(boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    (mem_boundary_components_iff T.boundary J C).mp hC
  obtain ⟨C', hCPrimeComp, hIrredComponent, hmaps, hgen⟩ :=
    exists_component_preimage_over g hg hS hCompC y hy
  exact ⟨C', (mem_components_fieldPullback_iff T Y k' q g J C').mpr hCPrimeComp, hIrredComponent, hgen⟩

private def subschemeOpenOfPreimage {X : Scheme.{u}} (W : X.IdealSheafData) (A : Set ↥X)
    (h : IsOpen (⇑W.subschemeι ⁻¹' A)) : W.subscheme.Opens :=
  ⟨⇑W.subschemeι ⁻¹' A, h⟩

private theorem quasiCompact_open_comp_closed {Z₁ Z₂ Z₃ : Scheme.{u}} (a : Z₁ ⟶ Z₂)
    (b : Z₂ ⟶ Z₃) [AlgebraicGeometry.IsOpenImmersion a] [AlgebraicGeometry.IsClosedImmersion b]
    (h : TopologicalSpace.NoetherianSpace ↥Z₃) :
    AlgebraicGeometry.QuasiCompact (a ≫ b) :=
  haveI := h
  haveI : TopologicalSpace.NoetherianSpace ↥Z₁ :=
    (((AlgebraicGeometry.Scheme.Hom.isClosedEmbedding b).toIsEmbedding.toIsInducing).comp
      a.isOpenEmbedding.toIsEmbedding.toIsInducing).noetherianSpace
  ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

private theorem ker_open_comap_flat {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g]
    (W : X.IdealSheafData) (W' : Y.IdealSheafData) (hW : W' = W.comap g)
    (A : Set ↥X) (A' : Set ↥Y) (hA' : A' = ⇑g ⁻¹' A)
    (hA : IsOpen (⇑W.subschemeι ⁻¹' A))
    (hqc : AlgebraicGeometry.QuasiCompact ((subschemeOpenOfPreimage W A hA).ι ≫ W.subschemeι)) :
    ∃ h' : IsOpen (⇑W'.subschemeι ⁻¹' A'),
      (Scheme.Hom.ker ((subschemeOpenOfPreimage W A hA).ι ≫ W.subschemeι)).comap g =
        Scheme.Hom.ker ((subschemeOpenOfPreimage W' A' h').ι ≫ W'.subschemeι) := by
  subst hW
  subst hA'
  have := hqc
  have hbase : ∀ x : ↥(W.comap g).subscheme,
      W.subschemeι (subschemeComapMap2 W g x) = g ((W.comap g).subschemeι x) := by
    intro x
    exact congrArg (fun m : (W.comap g).subscheme ⟶ X => m x) (subschemeComapMap_comp W g)
  have hPreimageEq : ⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)
      = ⇑(subschemeComapMap2 W g) ⁻¹' (⇑W.subschemeι ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage]
    rw [hbase x]
  have hopen : IsOpen (⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)) := by
    rw [hPreimageEq]
    exact hA.preimage (subschemeComapMap2 W g).continuous
  refine ⟨hopen, ?_⟩
  have hV : subschemeOpenOfPreimage (W.comap g) (⇑g ⁻¹' A) hopen
      = subschemeComapMap2 W g ⁻¹ᵁ subschemeOpenOfPreimage W A hA := by
    apply TopologicalSpace.Opens.ext
    exact hPreimageEq
  rw [hV]
  have hPullbackRestrict := (AlgebraicGeometry.isPullback_morphismRestrict (subschemeComapMap2 W g)
    (subschemeOpenOfPreimage W A hA)).paste_vert (subschemeComapMap_isPullback W g)
  have := quasi_compact_of_pullback hPullbackRestrict
  exact (ker_eq_comap_of_flat_pullback hPullbackRestrict).symm

theorem componentUnionIdeal_comap_flat (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.pullbackOverField Y k' q g).Valid3)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ boundaryIntersectionComponents T.boundary J)
    (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    ∃ hOpen37 : IsOpen (⇑(boundaryIntersectionIdeal (T.pullbackOverField Y k' q g).boundary
            (J.image (fieldPullbackBoundaryIndex T Y k' q g))).subschemeι ⁻¹'
          ⋃₀ {C' : Set ↥Y | C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
              (J.image (fieldPullbackBoundaryIndex T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
      (componentUnionIdeal T.boundary J 𝒞 hOpen36).comap g =
        componentUnionIdeal (T.pullbackOverField Y k' q g).boundary
          (J.image (fieldPullbackBoundaryIndex T Y k' q g))
          {C' : Set ↥Y | C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
              (J.image (fieldPullbackBoundaryIndex T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} hOpen37 := by
  classical
  have := hT.is_noetherian
  have hns : TopologicalSpace.NoetherianSpace ↥T.scheme := inferInstance
  have hSupportClosed : IsClosed (↑(boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    (boundaryIntersectionIdeal T.boundary J).support.2
  have hPreimageSupportClosed : IsClosed (⇑g ⁻¹' (↑(boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme)) :=
    hSupportClosed.preimage g.continuous
  have hU : (⋃₀ {C' : Set ↥Y | C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
        (J.image (fieldPullbackBoundaryIndex T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
      = ⇑g ⁻¹' ⋃₀ 𝒞 := by
    ext y
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨C', ⟨-, C, hC8, hmaps⟩, hIrredComponent⟩
      exact ⟨C, hC8, hmaps hIrredComponent⟩
    · rintro ⟨C, hC8, hyMemC⟩
      obtain ⟨C', hCPrimeMem, hIrredComponent, hgen⟩ :=
        exists_component_fieldPullback_over T hT Y k' q g hT' J C (h𝒞 hC8) y hyMemC
      obtain ⟨C₀, hBaseComp, hComponentImage2, hBaseGen⟩ :=
        component_fieldPullback_maps_to T hT Y k' q g hT' J C' hCPrimeMem
      obtain ⟨genericPoint5, hGenericPoint6⟩ := IsIrreducibleComponentOf.exists_generic_point6
        ((mem_components_fieldPullback_iff T Y k' q g J C').mp hCPrimeMem) hPreimageSupportClosed
      obtain ⟨ξ, hξ⟩ := IsIrreducibleComponentOf.exists_generic_point6
        ((mem_boundary_components_iff T.boundary J C).mp (h𝒞 hC8)) hSupportClosed
      obtain ⟨genericPt2, hGeneric11⟩ := IsIrreducibleComponentOf.exists_generic_point6
        ((mem_boundary_components_iff T.boundary J C₀).mp hBaseComp) hSupportClosed
      have h1 : g genericPoint5 = ξ := hgen genericPoint5 ξ hGenericPoint6 hξ
      have h2 : g genericPoint5 = genericPt2 := hBaseGen genericPoint5 genericPt2 hGenericPoint6 hGeneric11
      have hClosureXi3 : closure ({ξ} : Set ↥T.scheme) = C := hξ
      have hGenericClosure2 : closure ({genericPt2} : Set ↥T.scheme) = C₀ := hGeneric11
      have h3 : C₀ = C := by rw [← hGenericClosure2, ← hClosureXi3, ← h1, ← h2]
      refine ⟨C', ⟨hCPrimeMem, C, hC8, ?_⟩, hIrredComponent⟩
      rw [← h3]
      exact hComponentImage2
  have hqc := quasiCompact_open_comp_closed
    (subschemeOpenOfPreimage (boundaryIntersectionIdeal T.boundary J) (⋃₀ 𝒞) hOpen36).ι
    (boundaryIntersectionIdeal T.boundary J).subschemeι hns
  obtain ⟨h', hCompat2⟩ := ker_open_comap_flat g (boundaryIntersectionIdeal T.boundary J)
    (boundaryIntersectionIdeal (T.pullbackOverField Y k' q g).boundary (J.image (fieldPullbackBoundaryIndex T Y k' q g)))
    (boundaryIntersectionIdeal_fieldPullback T Y k' q g J) (⋃₀ 𝒞)
    (⋃₀ {C' : Set ↥Y | C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
        (J.image (fieldPullbackBoundaryIndex T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
    hU hOpen36 hqc
  exact ⟨h', hCompat2⟩

def IsLocallyBoundaryMonomial (T : ResolutionProblem.{u}) : Prop :=
  ∀ x ∈ orderLocus T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
    ∃ a : Fin T.boundary.length → ℕ,
      T.ideal.comap U.ι =
        (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤

theorem isLocallyBoundaryMonomial_iff (T : ResolutionProblem.{u}) :
    IsLocallyBoundaryMonomial T ↔
      ∀ x ∈ orderLocus T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
        ∃ a : Fin T.boundary.length → ℕ,
          T.ideal.comap U.ι =
            (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤ :=
  Iff.rfl

end SchemeGeometry

end
