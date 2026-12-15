/- Reading edition
Proves that generalizing morphisms preserve boundary component avoidance and ideal
factorizations, then specializes the result to flat and smooth morphisms.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateBlowupChartIdealTransforms
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.I.IdealSupportComponentsAndGenericOrders
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MonomialResidualSplitOfIdealSheaf
import R.AdditionalResults.B.BoundaryMonomialFactorization

open AlgebraicGeometry CategoryTheory

universe u

namespace SchemeGeometry

variable {X Y : Scheme.{u}}

private theorem comap_finset_prod2 {ι : Type*} (s : Finset ι) (F : ι → X.IdealSheafData)
    (h : Y ⟶ X) : (∏ i ∈ s, F i).comap h = ∏ i ∈ s, (F i).comap h := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Scheme.IdealSheafData.comap_mul, ih]

theorem comap_preimage_open_eq_restrict (h : Y ⟶ X) (J : X.IdealSheafData) (U : X.Opens) :
    (J.comap h).comap (h ⁻¹ᵁ U).ι = (J.comap U.ι).comap (h ∣_ U) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

theorem support_comap_subset_boundary_union (h : Y ⟶ X) (E : List X.IdealSheafData)
    (M : X.IdealSheafData) (hM : (M.support : Set X) ⊆ ⋃ D ∈ E, (D.support : Set X)) :
    ((M.comap h).support : Set Y) ⊆
      ⋃ D ∈ E.map (fun D : X.IdealSheafData => D.comap h), (D.support : Set Y) := by
  intro y hy
  have hy' : h.base y ∈ (M.support : Set X) := Scheme.IdealSheafData.mem_support_comap_iff.mp hy
  obtain ⟨D, hD, hyMemSupport⟩ := Set.mem_iUnion₂.mp (hM hy')
  refine Set.mem_iUnion₂.mpr ⟨D.comap h, List.mem_map.mpr ⟨D, hD, rfl⟩, ?_⟩
  exact Scheme.IdealSheafData.mem_support_comap_iff.mpr hyMemSupport

theorem isLocallyMonomial.comap2 {E : List X.IdealSheafData} {M : X.IdealSheafData}
    (hM : isLocallyMonomial E M) (h : Y ⟶ X) :
    isLocallyMonomial (E.map (fun D : X.IdealSheafData => D.comap h)) (M.comap h) := by
  intro y
  obtain ⟨U, hU, a, ha⟩ := hM (h.base y)
  have hlen : (E.map (fun D : X.IdealSheafData => D.comap h)).length = E.length := by simp
  refine ⟨h ⁻¹ᵁ U, hU, fun i => a (Fin.cast hlen i), ?_⟩
  have hMapGet : ∀ i : Fin (E.map (fun D : X.IdealSheafData => D.comap h)).length,
      (E.map (fun D : X.IdealSheafData => D.comap h)).get i
        = (E.get (Fin.cast hlen i)).comap h := by
    intro i
    simp [List.get_eq_getElem]
  have hFactorComap : ∀ i : Fin E.length,
      (((E.get i).comap U.ι) ^ a i).comap (h ∣_ U)
        = ((E.get i).comap h).comap (h ⁻¹ᵁ U).ι ^ a i := by
    intro i
    rw [Scheme.IdealSheafData.comap_pow, ← comap_preimage_open_eq_restrict h (E.get i) U]
  have hProdComap : (∏ i : Fin E.length, (((E.get i).comap U.ι) ^ a i).comap (h ∣_ U))
      = ∏ i : Fin E.length, ((E.get i).comap h).comap (h ⁻¹ᵁ U).ι ^ a i :=
    Finset.prod_congr rfl (fun i _ => hFactorComap i)
  rw [comap_preimage_open_eq_restrict h M U, ha, comap_finset_prod2, hProdComap,
    ← Fin.prod_congr'
      (fun j : Fin E.length => ((E.get j).comap h).comap (h ⁻¹ᵁ U).ι ^ a j) hlen]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [hMapGet i]

theorem component_avoidance_of_generalizing (h : Y ⟶ X) (hg : GeneralizingMap (fun y : Y => h.base y))
    (E : List X.IdealSheafData) (N : X.IdealSheafData)
    (hN : ∀ D ∈ E, ∀ C : Set X, IsIrreducible C → C ⊆ (D.support : Set X) →
      (∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C) →
      ¬ C ⊆ (N.support : Set X)) :
    ∀ D ∈ E.map (fun D : X.IdealSheafData => D.comap h), ∀ C : Set Y, IsIrreducible C →
      C ⊆ (D.support : Set Y) →
      (∀ C' : Set Y, IsIrreducible C' → C' ⊆ (D.support : Set Y) → C ⊆ C' → C' ⊆ C) →
      ¬ C ⊆ ((N.comap h).support : Set Y) := by
  rintro D' hD' C hC hCSubset hCSpec hScaled
  obtain ⟨D, hD, hDEq⟩ := List.mem_map.mp hD'
  have hDEqComap : D' = D.comap h := hDEq.symm
  subst hDEqComap
  have hCClosed : IsClosed C := by
    rw [← closure_subset_iff_isClosed]
    exact hCSpec (closure C) hC.closure
      (closure_minimal hCSubset (D.comap h).support.isClosed) subset_closure
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC hCClosed
  have hXiMemC : ξ ∈ C := by
    rw [← hξ]
    exact subset_closure (Set.mem_singleton ξ)
  have hxD : h.base ξ ∈ (D.support : Set X) :=
    Scheme.IdealSheafData.mem_support_comap_iff.mp (hCSubset hXiMemC)
  have hImageMemSupport : h.base ξ ∈ (N.support : Set X) :=
    Scheme.IdealSheafData.mem_support_comap_iff.mp (hScaled hXiMemC)
  refine hN D hD (closure ({h.base ξ} : Set X)) isIrreducible_singleton.closure
    (closure_minimal (Set.singleton_subset_iff.mpr hxD) D.support.isClosed) ?_
    (closure_minimal (Set.singleton_subset_iff.mpr hImageMemSupport) N.support.isClosed)
  intro C'' hC'' hContainment2 hsub
  obtain ⟨η, hη⟩ := QuasiSober.sober hC''.closure isClosed_closure
  have hEtaMemClosure : η ∈ closure C'' := by
    rw [← hη]
    exact subset_closure (Set.mem_singleton η)
  have hEtaMemSupport : η ∈ (D.support : Set X) :=
    closure_minimal hContainment2 D.support.isClosed hEtaMemClosure
  have hEtaSpecializes : η ⤳ h.base ξ := by
    refine specializes_iff_mem_closure.mpr ?_
    rw [hη]
    exact subset_closure (hsub (subset_closure (Set.mem_singleton _)))
  obtain ⟨preimagePoint, hPreimageMem, hLiftImage⟩ := hg hEtaSpecializes
  have hImageEqEta : h.base preimagePoint = η := hLiftImage
  have hLiftMemSupport : preimagePoint ∈ ((D.comap h).support : Set Y) := by
    refine Scheme.IdealSheafData.mem_support_comap_iff.mpr ?_
    rw [hImageEqEta]
    exact hEtaMemSupport
  have hClosureSubset : closure ({preimagePoint} : Set Y) ⊆ ((D.comap h).support : Set Y) :=
    closure_minimal (Set.singleton_subset_iff.mpr hLiftMemSupport) (D.comap h).support.isClosed
  have hSubsetLiftClosure : C ⊆ closure ({preimagePoint} : Set Y) := by
    rw [← hξ]
    exact closure_minimal
      (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hPreimageMem)) isClosed_closure
  have hClosureSubsetC : closure ({preimagePoint} : Set Y) ⊆ C :=
    hCSpec (closure ({preimagePoint} : Set Y)) isIrreducible_singleton.closure hClosureSubset hSubsetLiftClosure
  have hLiftMemC : preimagePoint ∈ C := hClosureSubsetC (subset_closure (Set.mem_singleton _))
  have hspec : ξ ⤳ preimagePoint := by
    refine specializes_iff_mem_closure.mpr ?_
    rw [hξ]
    exact hLiftMemC
  have hImageSpecializes2 : h.base ξ ⤳ h.base preimagePoint := hspec.map h.continuous
  have hEtaMemImageClosure : η ∈ closure ({h.base ξ} : Set X) := by
    rw [← hImageEqEta]
    exact specializes_iff_mem_closure.mp hImageSpecializes2
  intro z hz
  have hzMemClosure : z ∈ closure C'' := subset_closure hz
  rw [← hη] at hzMemClosure
  exact closure_minimal (Set.singleton_subset_iff.mpr hEtaMemImageClosure) isClosed_closure hzMemClosure

theorem comap_of_generalizing (h : Y ⟶ X)
    (hg : GeneralizingMap (fun y : Y => h.base y)) {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : BoundaryFactorization E I M N) :
    BoundaryFactorization (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) where
  eq_mul := by rw [hs.eq_mul, Scheme.IdealSheafData.comap_mul]
  supportSubset := support_comap_subset_boundary_union h E M hs.supportSubset
  monomial := hs.monomial.comap2 h
  minor2 := component_avoidance_of_generalizing h hg E N hs.minor2

theorem generalizing_of_flat (h : Y ⟶ X) [AlgebraicGeometry.Flat h] :
    GeneralizingMap (fun y : Y => h.base y) :=
  AlgebraicGeometry.Flat.generalizingMap h

theorem comap_of_flat (h : Y ⟶ X) [AlgebraicGeometry.Flat h]
    {E : List X.IdealSheafData} {I M N : X.IdealSheafData} (hs : BoundaryFactorization E I M N) :
    BoundaryFactorization (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) :=
  comap_of_generalizing h (generalizing_of_flat h) hs

theorem comap_of_smooth (h : Y ⟶ X) [AlgebraicGeometry.Smooth h]
    {E : List X.IdealSheafData} {I M N : X.IdealSheafData} (hs : BoundaryFactorization E I M N) :
    BoundaryFactorization (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) := by
  have : AlgebraicGeometry.Flat h := inferInstance
  exact comap_of_flat h hs

namespace BoundaryFactorization

theorem comap3 {E : List X.IdealSheafData} {I M N : X.IdealSheafData}
    (hs : BoundaryFactorization E I M N) (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] :
    BoundaryFactorization (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) :=
  comap_of_smooth h hs

end BoundaryFactorization

end SchemeGeometry
