/- Reading edition
Shows that components of intersections of strict boundary transforms arise from unselected
original components and that their generic points avoid the exceptional divisor.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.B.BoundaryPullbackLocalFactorization
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.S.StrictTransformRestrictedToCenter
import R.AdditionalResults.N.NormalCrossingsAcrossBlowups
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.A.AffineOpenNeighborhoods
import R.AdditionalResults.G.GenericPointsAndIdealSheafSupports
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.S.StrictTransformComponentsGenericPoints
import R.AdditionalResults.B.BoundaryComponentUnionCenters
import R.AdditionalResults.C.CoordinateIdealsAndBoundarySmoothness
import R.AdditionalResults.B.BoundaryIntersectionComponents
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem getElem_transformed_boundary_of_lt {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (i : ℕ) (hi : i < L.length)
    (hi' : i < (L.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]).length) :
    (L.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z])[i]'hi'
      = strictTransformIdeal π Z (L[i]'hi) := by
  have h1 : i < (L.map (strictTransformIdeal π Z)).length := by
    rw [List.length_map]; exact hi
  exact (List.getElem_append_left h1).trans (List.getElem_map _)

private theorem getElem_transformed_boundary_last {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (hi' : L.length < (L.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]).length) :
    (L.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z])[L.length]'hi'
      = exceptionalIdeal π Z := by
  simp [List.getElem_append_right]

theorem get_strict_transform_index2 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    (transformedBoundary π Z L).get (strictTransformIndex π Z L j) = strictTransformIdeal π Z (L.get j) := by
  simp only [List.get_eq_getElem]
  exact getElem_transformed_boundary_of_lt π Z L (j : ℕ) j.isLt _

theorem mem_boundary_intersection_support_iff {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (y : ↥Y) :
    y ∈ (boundaryIntersectionIdeal L J).support ↔ ∀ j ∈ J, y ∈ (L.get j).support := by
  have hsup : ∀ A B : Y.IdealSheafData,
      y ∈ (A ⊔ B).support ↔ y ∈ A.support ∧ y ∈ B.support := by
    intro A B
    rw [Scheme.IdealSheafData.support_sup]
    exact Iff.rfl
  rw [boundary_intersection_ideal_eq]
  induction J using Finset.induction_on with
  | empty =>
      have hbot : (⨆ j ∈ (∅ : Finset (Fin L.length)), L.get j) = ⊥ := by simp
      rw [hbot]
      constructor
      · intro _ j hj
        exact absurd hj (Finset.notMem_empty j)
      · intro _
        rw [mem_support_iff_stalk_le_maximal, stalk_ideal_bot]
        exact bot_le
  | insert a s _ ih =>
      rw [Finset.iSup_insert, hsup, Finset.forall_mem_insert]
      exact and_congr_right fun _ => ih

theorem mem_strict_support_off_center_iff {X X' : Scheme.{u}}
    [IsLocallyNoetherian X'] (π : X' ⟶ X) (Z D : X.IdealSheafData) (x' : ↥X')
    (hx' : π x' ∉ Z.support) :
    x' ∈ (strictTransformIdeal π Z D).support ↔ π x' ∈ D.support := by
  have hsupp : ((strictTransformIdeal π Z D).support : Set ↥X') =
      closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X))) :=
    strict_support_eq_closure_preimage π Z D
  constructor
  · intro hx
    have h1 : x' ∈ closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X))) := by
      have h0 : x' ∈ ((strictTransformIdeal π Z D).support : Set ↥X') := hx
      rw [hsupp] at h0
      exact h0
    have h2 : closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X)))
        ⊆ ⇑π.base ⁻¹' ((D.support : Set ↥X)) := by
      refine closure_minimal (fun y hy => hy.1) ?_
      exact (Scheme.IdealSheafData.support D).isClosed.preimage π.base.hom.continuous
    exact h2 h1
  · intro hx
    have h3 : x' ∈ ⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X)) := ⟨hx, hx'⟩
    have h4 := subset_closure h3
    rw [← hsupp] at h4
    exact h4

theorem mem_strict_intersection_support_iff (T : ResolutionProblem.{u}) (X' : Scheme.{u})
    (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (J : Finset (Fin T.boundary.length)) (x' : ↥X') :
    x' ∈ (boundaryIntersectionIdeal (transformedBoundary π Z T.boundary)
            (Finset.image (strictTransformIndex π Z T.boundary) J)).support ↔
      ∀ j ∈ J, x' ∈ (strictTransformIdeal π Z (T.boundary.get j)).support := by
  rw [mem_boundary_intersection_support_iff]
  constructor
  · intro h j hj
    have h1 := h (strictTransformIndex π Z T.boundary j) (Finset.mem_image_of_mem _ hj)
    rwa [get_strict_transform_index2] at h1
  · intro h j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [get_strict_transform_index2]
    exact h j hj

private theorem strict_intersection_off_center_iff {X X' : Scheme.{u}} [IsLocallyNoetherian X']
    (π : X' ⟶ X) (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J : Finset (Fin L.length)) (x' : ↥X') (hx' : π x' ∉ Z.support) :
    x' ∈ (boundaryIntersectionIdeal (transformedBoundary π Z L) (J.image (strictTransformIndex π Z L))).support ↔
      π x' ∈ (boundaryIntersectionIdeal L J).support := by
  rw [mem_boundary_intersection_support_iff, mem_boundary_intersection_support_iff]
  constructor
  · intro h j hj
    have h1 := h (strictTransformIndex π Z L j) (Finset.mem_image_of_mem _ hj)
    rw [get_strict_transform_index2] at h1
    exact (mem_strict_support_off_center_iff π Z (L.get j) x' hx').mp h1
  · intro h j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [get_strict_transform_index2]
    exact (mem_strict_support_off_center_iff π Z (L.get j) x' hx').mpr (h j hj)

private theorem generic_point_not_mem_exceptional
    (T : ResolutionProblem.{u}) (Z : T.scheme.IdealSheafData)
    (hInvBoundary : CenterHasNormalCrossings T.structureMap2 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : isBlowup π Z)
    [IsLocallyNoetherian X'] [NoetherianSpace ↥X']
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥X')
    (hComponentIrreducible : IsIrreducible C')
    (hComponentSupport : C' ⊆ (↑(boundaryIntersectionIdeal (transformedBoundary π Z T.boundary)
        (J.image (strictTransformIndex π Z T.boundary))).support : Set ↥X'))
    (hComponentMaximal : ∀ D : Set ↥X', IsIrreducible D → C' ⊆ D →
        D ⊆ (↑(boundaryIntersectionIdeal (transformedBoundary π Z T.boundary)
          (J.image (strictTransformIndex π Z T.boundary))).support : Set ↥X') → D = C')
    (genericPoint5 : ↥X') (hGeneric10 : IsGenericPoint genericPoint5 C') :
    genericPoint5 ∉ (exceptionalIdeal π Z).support := by
  intro hmem
  have hImageMem : π genericPoint5 ∈ Z.support := by
    have h0 : genericPoint5 ∈ (↑(Z.comap π).support : Set ↥X') := hmem
    rw [support_comap_eq_preimage π Z] at h0
    exact h0
  have hMemComb : genericPoint5 ∈ (boundaryIntersectionIdeal (transformedBoundary π Z T.boundary)
      (J.image (strictTransformIndex π Z T.boundary))).support := hComponentSupport hGeneric10.mem
  have hpos := normal_crossings_at_over_center
    T.structureMap2 π Z T.boundary hπ hInvBoundary genericPoint5 hImageMem
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := hpos
  have hlen : (T.boundary.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]).length
      = T.boundary.length + 1 := by simp
  have hnlt : T.boundary.length
      < (T.boundary.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]).length := by
    rw [hlen]; exact Nat.lt_succ_self _
  have hLastEq2 :
      (T.boundary.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z])[T.boundary.length]'hnlt
        = exceptionalIdeal π Z := getElem_transformed_boundary_last π Z T.boundary hnlt
  have hexists : ∃ t : Fin m, a T.boundary.length = some t := by
    cases hh : a T.boundary.length with
    | none =>
        exfalso
        have h0 := hnone T.boundary.length hnlt hh
        rw [hLastEq2] at h0
        exact not_mem_support_of_restrict_ideal_eq_top (exceptionalIdeal π Z) U genericPoint5 hxU h0 hmem
    | some t => exact ⟨t, rfl⟩
  obtain ⟨t₀, ht0Spec2⟩ := hexists
  have hExcRestrict : restrictIdeal2 (exceptionalIdeal π Z) U = c.coordinateIdeal {t₀} := by
    have h0 := hsome T.boundary.length hnlt t₀ ht0Spec2
    rwa [hLastEq2] at h0
  have hBoundaryIdx : ∀ j : Fin T.boundary.length, ∃ t : Fin m,
      j ∈ J → (a (j : ℕ) = some t ∧
        restrictIdeal2 (strictTransformIdeal π Z (T.boundary.get j)) U = c.coordinateIdeal {t}) := by
    intro j
    by_cases hj : j ∈ J
    · have hIndexLt6 : (j : ℕ)
          < (T.boundary.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]).length := by
        rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
      have hGetEq : (T.boundary.map (strictTransformIdeal π Z)
            ++ [exceptionalIdeal π Z])[(j : ℕ)]'hIndexLt6
          = strictTransformIdeal π Z (T.boundary.get j) := by
        rw [List.get_eq_getElem]
        exact getElem_transformed_boundary_of_lt π Z T.boundary (j : ℕ) j.isLt hIndexLt6
      have hStrictMem : genericPoint5 ∈ (strictTransformIdeal π Z (T.boundary.get j)).support :=
        (mem_strict_intersection_support_iff T X' π Z J genericPoint5).mp hMemComb j hj
      cases hh : a (j : ℕ) with
      | none =>
          exfalso
          have h0 := hnone (j : ℕ) hIndexLt6 hh
          rw [hGetEq] at h0
          exact not_mem_support_of_restrict_ideal_eq_top _ U genericPoint5 hxU h0 hStrictMem
      | some t =>
          refine ⟨t, fun _ => ⟨rfl, ?_⟩⟩
          have h0 := hsome (j : ℕ) hIndexLt6 t hh
          rwa [hGetEq] at h0
    · exact ⟨t₀, fun h => absurd h hj⟩
  choose indexMap5 hIndexSpec2 using hBoundaryIdx
  have ht0NotMem : t₀ ∉ J.image indexMap5 := by
    intro hcon
    obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp hcon
    have h1 : a (j : ℕ) = some t₀ := by rw [(hIndexSpec2 j hj).1, hjEq]
    have hIndexLt6 : (j : ℕ)
        < (T.boundary.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]).length := by
      rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
    have h2 := hinj (j : ℕ) hIndexLt6 T.boundary.length hnlt t₀ h1 ht0Spec2
    exact absurd h2 (Nat.ne_of_lt j.isLt)
  have hBoundaryRestrict2 : restrictIdeal2 (boundaryIntersectionIdeal (transformedBoundary π Z T.boundary)
        (J.image (strictTransformIndex π Z T.boundary))) U
      = ⨆ j' ∈ J.image (strictTransformIndex π Z T.boundary),
          restrictIdeal2 ((transformedBoundary π Z T.boundary).get j') U := by
    rw [boundary_intersection_ideal_eq]
    exact StandardBoundaryProperties.restrict_ideal_finset_iSup U
      (fun j' => (transformedBoundary π Z T.boundary).get j') _
  have hSupImage : (⨆ j' ∈ J.image (strictTransformIndex π Z T.boundary),
          restrictIdeal2 ((transformedBoundary π Z T.boundary).get j') U)
      = ⨆ j ∈ J, restrictIdeal2
          ((transformedBoundary π Z T.boundary).get (strictTransformIndex π Z T.boundary j)) U :=
    Finset.iSup_finset_image
  have hSupEq : (⨆ j ∈ J, restrictIdeal2
          ((transformedBoundary π Z T.boundary).get (strictTransformIndex π Z T.boundary j)) U)
      = ⨆ j ∈ J, c.coordinateIdeal {indexMap5 j} := by
    refine iSup_congr fun j => iSup_congr fun hj => ?_
    rw [get_strict_transform_index2]
    exact (hIndexSpec2 j hj).2
  have hSupEq5 : (⨆ j ∈ J, c.coordinateIdeal {indexMap5 j}) = c.coordinateIdeal (J.image indexMap5) := by
    rw [StandardBoundaryProperties.coordinate_ideal_eq_iSup, Finset.iSup_finset_image]
  have hZU : restrictIdeal2 (boundaryIntersectionIdeal (transformedBoundary π Z T.boundary)
        (J.image (strictTransformIndex π Z T.boundary))) U = c.coordinateIdeal (J.image indexMap5) :=
    hBoundaryRestrict2.trans (hSupImage.trans (hSupEq.trans hSupEq5))
  obtain ⟨O, hOpenO, hONonempty, hMembership⟩ := exists_open_inside_max_irreducible
    ((↑(boundaryIntersectionIdeal (transformedBoundary π Z T.boundary)
        (J.image (strictTransformIndex π Z T.boundary))).support : Set ↥X'))
    (Scheme.IdealSheafData.support (boundaryIntersectionIdeal (transformedBoundary π Z T.boundary)
      (J.image (strictTransformIndex π Z T.boundary)))).isClosed C' hComponentIrreducible hComponentSupport hComponentMaximal
  have hMemO : genericPoint5 ∈ O := by
    obtain ⟨y, hyO, hyA⟩ := hONonempty
    exact (hGeneric10.mem_open_set_iff hOpenO).mpr ⟨y, hMembership ⟨hyO, hyA⟩, hyO⟩
  obtain ⟨V, hxV2, hVSub⟩ :=
    AlgebraicGeometry.Scheme.exists_affineOpen_mem_le (X := X') (x := genericPoint5)
      (U := U ⊓ ⟨O, hOpenO⟩) ⟨hxU, hMemO⟩
  have hVU : (V : X'.Opens) ≤ U := le_trans hVSub inf_le_left
  have hBoundaryRestrict : restrictIdeal2 (boundaryIntersectionIdeal (transformedBoundary π Z T.boundary)
        (J.image (strictTransformIndex π Z T.boundary))) (V : X'.Opens)
      = (c.restrict2 hVU).coordinateIdeal (J.image indexMap5) :=
    restrict_coordinate_ideal_of_le hVU c _ _ hZU
  have hExcRestrict2 : restrictIdeal2 (exceptionalIdeal π Z) (V : X'.Opens)
      = (c.restrict2 hVU).coordinateIdeal {t₀} :=
    restrict_coordinate_ideal_of_le hVU c _ _ hExcRestrict
  refine center_not_subset_of_coord_not_mem (π ≫ T.structureMap2) V.2
    (c.restrict2 hVU) _ _ (J.image indexMap5) t₀ ht0NotMem hBoundaryRestrict hExcRestrict2 genericPoint5 hxV2 hMemComb ?_
  rintro x ⟨hxA, hxV⟩
  have hxVO := hVSub hxV
  have hxO : x ∈ O := hxVO.2
  have hCE : C' ⊆ (↑(exceptionalIdeal π Z).support : Set ↥X') :=
    (hGeneric10.mem_closed_set_iff
      (Scheme.IdealSheafData.support (exceptionalIdeal π Z)).isClosed).mp hmem
  exact hCE (hMembership ⟨hxO, hxA⟩)

theorem strict_intersection_component_lift :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ boundaryIntersectionComponents T.boundary J₀,
          ∀ (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞)) (X' : Scheme.{u})
            (π : X' ⟶ T.scheme),
            isBlowup π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ boundaryIntersectionComponents
                      (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary)
                      (Finset.image
                        (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary) J),
                  ∀ genericPoint5 : ↥X', IsGenericPoint genericPoint5 C' →
                    genericPoint5 ∉ (exceptionalIdeal π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36)).support ∧
                      ∃ C ∈ boundaryIntersectionComponents T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              (↑(exceptionalIdeal π
                                  (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36)).support : Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π genericPoint5 = ξ := by
  intro T hT J₀ 𝒞 h𝒞 hOpen36 X' π hπ J C' hC' genericPoint5 hGeneric10
  have : IsNoetherian T.scheme := hT.is_noetherian
  have : IsNoetherian X' := noetherian_of_blowup hπ
  have : IsLocallyNoetherian X' := inferInstance
  have : NoetherianSpace ↥X' := inferInstance
  obtain ⟨hComponentIrreducible, hComponentSupport, hComponentMaximal⟩ := hC'
  have hInvBoundary : CenterHasNormalCrossings T.structureMap2 (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary :=
    BoundaryComponentUnionCenters.component_union_has_normal_crossings T hT J₀ 𝒞 h𝒞 hOpen36
  have hNotMemSupport : genericPoint5 ∉ (exceptionalIdeal π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36)).support :=
    generic_point_not_mem_exceptional T _ hInvBoundary X' π hπ J C' hComponentIrreducible hComponentSupport hComponentMaximal genericPoint5 hGeneric10
  have hImageNotMem : π genericPoint5 ∉ (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36).support := by
    intro hcon
    apply hNotMemSupport
    have h0 : genericPoint5 ∈ (↑((componentUnionIdeal T.boundary J₀ 𝒞 hOpen36).comap π).support : Set ↥X') := by
      rw [support_comap_eq_preimage]
      exact hcon
    exact h0
  have hMemComb : genericPoint5 ∈ (boundaryIntersectionIdeal
      (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary)
      (J.image (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary))).support :=
    hComponentSupport hGeneric10.mem
  have hSupportMem : π genericPoint5 ∈ (boundaryIntersectionIdeal T.boundary J).support :=
    (strict_intersection_off_center_iff π _ T.boundary J genericPoint5 hImageNotMem).mp hMemComb
  have hClosedSupport : IsClosed ((boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    (Scheme.IdealSheafData.support (boundaryIntersectionIdeal T.boundary J)).isClosed
  have hClosureEq : closure ({π genericPoint5} : Set ↥T.scheme)
      ⊆ ((boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr hSupportMem) hClosedSupport
  have hmax : ∀ D : Set ↥T.scheme, IsIrreducible D → closure ({π genericPoint5} : Set ↥T.scheme) ⊆ D →
      D ⊆ ((boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme) →
      D = closure ({π genericPoint5} : Set ↥T.scheme) := by
    intro D hDIrred hCD hDA
    obtain ⟨η, hGeneric⟩ : ∃ η : ↥T.scheme, IsGenericPoint η (closure D) :=
      QuasiSober.sober (IsIrreducible.closure hDIrred) isClosed_closure
    have hMemClosureD : π genericPoint5 ∈ closure D :=
      subset_closure (hCD (subset_closure (Set.mem_singleton _)))
    have hEtaNotMem : η ∉ (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36).support := by
      intro hcon
      apply hImageNotMem
      have h1 : closure D
          ⊆ (↑(componentUnionIdeal T.boundary J₀ 𝒞 hOpen36).support : Set ↥T.scheme) := by
        rw [← hGeneric]
        exact closure_minimal (Set.singleton_subset_iff.mpr hcon)
          (Scheme.IdealSheafData.support (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36)).isClosed
      exact h1 hMemClosureD
    have hs : π genericPoint5 ∈ closure ({η} : Set ↥T.scheme) := by
      rw [hGeneric]; exact hMemClosureD
    obtain ⟨x, hxMem, hClosureMem⟩ := exists_generization_lift_off_center π
      (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) hπ η hEtaNotMem genericPoint5 hImageNotMem hs
    have hxNotMem4 : π x ∉ (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36).support := by
      rw [hxMem]; exact hEtaNotMem
    have hxBoundary : x ∈ (boundaryIntersectionIdeal
        (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary)
        (J.image (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary))).support := by
      refine (strict_intersection_off_center_iff π _ T.boundary J x hxNotMem4).mpr ?_
      have h1 : π x ∈ closure D := by
        rw [hxMem]; exact hGeneric.mem
      exact (closure_minimal hDA hClosedSupport) h1
    have hClosureSub2 : closure ({x} : Set ↥X') ⊆ (↑(boundaryIntersectionIdeal
        (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary)
        (J.image (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary))).support
          : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr hxBoundary)
        (Scheme.IdealSheafData.support (boundaryIntersectionIdeal
          (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary)
          (J.image (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary)))).isClosed
    have hCSubClosure : C' ⊆ closure ({x} : Set ↥X') :=
      (hGeneric10.mem_closed_set_iff isClosed_closure).mp hClosureMem
    have hClosureEq2 : closure ({x} : Set ↥X') = C' :=
      hComponentMaximal _ (IsIrreducible.closure isIrreducible_singleton) hCSubClosure hClosureSub2
    have hxC : x ∈ C' := by
      rw [← hClosureEq2]; exact subset_closure (Set.mem_singleton x)
    have hxSpecializes : x ∈ closure ({genericPoint5} : Set ↥X') := by
      rw [hGeneric10.def]
      exact hxC
    have hImageSpecializes : π x ∈ closure ({π genericPoint5} : Set ↥T.scheme) := by
      have hsub : closure ({genericPoint5} : Set ↥X')
          ⊆ ⇑π.base ⁻¹' closure ({π genericPoint5} : Set ↥T.scheme) := by
        refine closure_minimal (Set.singleton_subset_iff.mpr ?_) ?_
        · exact subset_closure (Set.mem_singleton _)
        · exact isClosed_closure.preimage π.base.hom.continuous
      exact hsub hxSpecializes
    refine Set.Subset.antisymm ?_ hCD
    have h2 : closure D ⊆ closure ({π genericPoint5} : Set ↥T.scheme) := by
      rw [← hGeneric]
      refine closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure
      rw [← hxMem]; exact hImageSpecializes
    exact fun z hz => h2 (subset_closure hz)
  have hClosureMem2 : closure ({π genericPoint5} : Set ↥T.scheme) ∈ boundaryIntersectionComponents T.boundary J :=
    ⟨IsIrreducible.closure isIrreducible_singleton, hClosureEq, hmax⟩
  have hNotMem : closure ({π genericPoint5} : Set ↥T.scheme) ∉ 𝒞 := by
    intro hcon
    apply hImageNotMem
    have h1 : π genericPoint5 ∈ ⋃₀ 𝒞 := ⟨_, hcon, subset_closure (Set.mem_singleton _)⟩
    rw [← support_componentUnionIdeal T hT J₀ 𝒞 h𝒞 hOpen36] at h1
    exact h1
  have hCEq : C' = closure ((⇑π ⁻¹' closure ({π genericPoint5} : Set ↥T.scheme)) \
      (↑(exceptionalIdeal π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36)).support : Set ↥X')) := by
    apply Set.Subset.antisymm
    · rw [← hGeneric10.def]
      refine closure_mono (Set.singleton_subset_iff.mpr ?_)
      exact ⟨subset_closure (Set.mem_singleton _), hNotMemSupport⟩
    · refine closure_minimal ?_ ?_
      · rintro x ⟨hx1, hx2⟩
        have hxNotMem4 : π x ∉ (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36).support := by
          intro hcon
          apply hx2
          have h0 : x ∈ (↑((componentUnionIdeal T.boundary J₀ 𝒞 hOpen36).comap π).support
              : Set ↥X') := by
            rw [support_comap_eq_preimage]
            exact hcon
          exact h0
        obtain ⟨x₀, hx₀, hxx₀⟩ := exists_generization_lift_off_center π
          (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) hπ (π genericPoint5) hImageNotMem x hxNotMem4 hx1
        have hx0Eq : x₀ = genericPoint5 :=
          injective_off_center π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) hπ x₀ genericPoint5
            (by rw [hx₀]; exact hImageNotMem) hImageNotMem hx₀
        rw [hx0Eq] at hxx₀
        rw [← hGeneric10.def]
        exact hxx₀
      · rw [← hGeneric10.def]
        exact isClosed_closure
  refine ⟨hNotMemSupport, closure ({π genericPoint5} : Set ↥T.scheme), hClosureMem2, hNotMem, hCEq, ?_⟩
  intro ξ hgen
  have h0 : IsGenericPoint (π genericPoint5) (closure ({π genericPoint5} : Set ↥T.scheme)) := rfl
  exact IsGenericPoint.eq h0 hgen

end SchemeGeometry

end
