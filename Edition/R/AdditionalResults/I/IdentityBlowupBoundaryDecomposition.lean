/- Reading edition
Shows that an identity blowup splits the selected boundary divisor into disjoint factors,
fixes other entries, and preserves simple normal crossings after restriction to that
divisor.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.StrictTransformAsSaturation
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateDivisorStrictTransforms
import R.AdditionalResults.S.StrictTransformRestrictedToCenter
import R.AdditionalResults.N.NormalCrossingsAcrossBlowups
import R.AdditionalResults.S.SimpleNormalCrossingsOnBoundaryComponents
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.G.GenericOrderAlongCoordinateDivisors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryComponentCentersInOrderLoci
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.SingleBlowupMarkedSequence
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

namespace IdentityBlowupBoundaryGeometry

private theorem mem_closed_compl_iff {α : Type u} [TopologicalSpace α]
    (S : TopologicalSpace.Closeds α) (x : α) : x ∈ S.compl ↔ x ∉ S := Iff.rfl

private theorem saturated_ideal_top_right {Y : Scheme.{u}} (F : Y.IdealSheafData) :
    saturatedIdeal F (⊤ : Y.IdealSheafData) = ⊤ := by
  have h := comap_le_strict_transform_ideal (𝟙 Y) F (⊤ : Y.IdealSheafData)
  rw [strict_transform_eq_saturated, Scheme.IdealSheafData.comap_id,
    Scheme.IdealSheafData.comap_id] at h
  exact top_le_iff.mp h

private theorem restrict_ideal_mul {X : Scheme.{u}} (A B : X.IdealSheafData) (U : X.Opens) :
    restrictIdeal2 (A * B) U = restrictIdeal2 A U * restrictIdeal2 B U :=
  Scheme.IdealSheafData.comap_mul A B U.ι

private theorem restrict_strict_transform_id {X : Scheme.{u}} [IsLocallyNoetherian X]
    (Z D : X.IdealSheafData) (U : X.Opens) :
    restrictIdeal2 (strictTransformIdeal (𝟙 X) Z D) U =
      saturatedIdeal (restrictIdeal2 Z U) (restrictIdeal2 D U) := by
  have h1 := restrict_strict_transform (𝟙 X) Z D U
  have h2 := strict_transform_comp_open U (𝟙 U.toScheme) Z D
  rw [Category.id_comp] at h2
  rw [h1, Category.comp_id, h2, strict_transform_eq_saturated, Scheme.IdealSheafData.comap_id,
    Scheme.IdealSheafData.comap_id]

private theorem list_map_eq_of_fixed {α : Type u} (g : α → α) : ∀ l : List α,
    (∀ (i : ℕ) (h : i < l.length), g (l[i]'h) = l[i]'h) → l.map g = l
  | [], _ => rfl
  | a :: t, h => by
      have h0 : g a = a := h 0 (Nat.succ_pos _)
      have ht : t.map g = t :=
        list_map_eq_of_fixed g t (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
      rw [List.map_cons, h0, ht]

private theorem eraseIdx_map_eq_of_fixed_elsewhere {α : Type u} (g : α → α) : ∀ (l : List α) (j : ℕ),
    (∀ (i : ℕ) (h : i < l.length), i ≠ j → g (l[i]'h) = l[i]'h) →
    (l.map g).eraseIdx j = l.eraseIdx j
  | [], _, _ => rfl
  | _ :: t, 0, h => by
      have ht : t.map g = t :=
        list_map_eq_of_fixed g t
          (fun i hi => h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_ne_zero i))
      show t.map g = t
      exact ht
  | a :: t, (m + 1), h => by
      have h0 : g a = a := h 0 (Nat.succ_pos _) (Nat.succ_ne_zero m).symm
      have ht := eraseIdx_map_eq_of_fixed_elsewhere g t m
        (fun i hi hij => h (i + 1) (Nat.succ_lt_succ hi) (fun e => hij (by omega)))
      show g a :: (t.map g).eraseIdx m = a :: t.eraseIdx m
      rw [h0, ht]

theorem strict_transform_other_boundary_eq (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) (i : ℕ) (hi : i < T.boundary.length) (hij : i ≠ j) :
    strictTransformIdeal (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)
        ((T.boundary.get ⟨i, hi⟩).comap (𝟙 T.scheme)) = T.boundary.get ⟨i, hi⟩ := by
  have := hV.is_noetherian
  rw [Scheme.IdealSheafData.comap_id]
  refine ext_of_local_restrict_eq _ _ fun x => ?_
  by_cases hx : x ∈ (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support
  · obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
      exists_boundary_component_chart T hV j hj x hx
    refine ⟨U, hxU, ?_⟩
    rw [restrict_strict_transform_id, hZU]
    cases hai : a i with
    | none =>
        rw [hnone i hi hai]
        exact saturated_ideal_top_right _
    | some t =>
        have htNeB : t ≠ b := by
          intro e
          apply hij
          refine hinj i j hi hj b ?_ hab
          rw [hai, e]
        have ht := hsome i hi t hai
        have hQuasiCompact3 : QuasiCompact
            (offSupportInclusion (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) (T.boundary.get ⟨i, hi⟩)) :=
          quasiCompact_off_support_locally_noetherian _ _
        have hQuasiCompact4 := quasiCompact_restrict_off_support
          (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) (T.boundary.get ⟨i, hi⟩) U
        rw [hZU, ht] at hQuasiCompact4
        have := hQuasiCompact4
        rw [ht]
        exact c.saturate_distinct_coordinate t b htNeB
  · refine ⟨(BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support.compl,
      (mem_closed_compl_iff _ _).mpr hx, ?_⟩
    have hst := strict_restrict_eq_comap_off_center (𝟙 T.scheme)
      (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) (T.boundary.get ⟨i, hi⟩)
      (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support.compl
      (fun y hy => by
        have h' : y ∉ (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support :=
          (mem_closed_compl_iff _ y).mp hy
        simpa using h')
    rw [hst, Scheme.IdealSheafData.comap_id]

theorem boundary_component_smooth_cartier (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsSmoothEffectiveCartierDivisor T.structureMap2 (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) :=
  ⟨boundary_component_is_cartier T hV j hj, smooth_boundary_component T hV j hj⟩

theorem strict_transform_mul_component_eq (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    strictTransformIdeal (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)
          ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme)) *
        BoundaryStepCompatibility.boundaryComponentIdeal T j hj =
      T.boundary.get ⟨j, hj⟩ := by
  have := hV.is_noetherian
  rw [Scheme.IdealSheafData.comap_id]
  refine ext_of_local_restrict_eq _ _ fun x => ?_
  by_cases hx : x ∈ (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support
  · obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
      exists_boundary_component_chart T hV j hj x hx
    refine ⟨U, hxU, ?_⟩
    have hSome3 := hsome j hj b hab
    have hQuasiCompact3 : QuasiCompact
        (offSupportInclusion (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) (T.boundary.get ⟨j, hj⟩)) :=
      quasiCompact_off_support_locally_noetherian _ _
    have hQuasiCompact4 := quasiCompact_restrict_off_support
      (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) (T.boundary.get ⟨j, hj⟩) U
    rw [hZU, hSome3] at hQuasiCompact4
    have := hQuasiCompact4
    rw [restrict_ideal_mul, restrict_strict_transform_id, hZU, hSome3,
      c.saturate_coordinate_self b, Scheme.IdealSheafData.top_mul]
  · refine ⟨(BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support.compl,
      (mem_closed_compl_iff _ _).mpr hx, ?_⟩
    have hRestrictTop : restrictIdeal2 (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)
        (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support.compl = ⊤ := by
      have h := exceptional_restrict_top_off_center (𝟙 T.scheme)
        (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support.compl
        (fun y hy => by
          have h' : y ∉ (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support :=
            (mem_closed_compl_iff _ y).mp hy
          simpa using h')
      rwa [exceptionalIdeal_id] at h
    have hst := strict_restrict_eq_comap_off_center (𝟙 T.scheme)
      (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) (T.boundary.get ⟨j, hj⟩)
      (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support.compl
      (fun y hy => by
        have h' : y ∉ (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support :=
          (mem_closed_compl_iff _ y).mp hy
        simpa using h')
    rw [restrict_ideal_mul, hst, Scheme.IdealSheafData.comap_id, hRestrictTop,
      Scheme.IdealSheafData.mul_top]

theorem strict_transform_disjoint_component (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    Disjoint
      ((strictTransformIdeal (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)
          ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))).support : Set ↥T.scheme)
      (((BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support : Set ↥T.scheme)) := by
  have := hV.is_noetherian
  rw [Scheme.IdealSheafData.comap_id, Set.disjoint_right]
  intro x hx
  obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
    exists_boundary_component_chart T hV j hj x hx
  have hSome3 := hsome j hj b hab
  have hQuasiCompact3 : QuasiCompact
      (offSupportInclusion (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) (T.boundary.get ⟨j, hj⟩)) :=
    quasiCompact_off_support_locally_noetherian _ _
  have hQuasiCompact4 := quasiCompact_restrict_off_support
    (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) (T.boundary.get ⟨j, hj⟩) U
  rw [hZU, hSome3] at hQuasiCompact4
  have := hQuasiCompact4
  have hres : restrictIdeal2 (strictTransformIdeal (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)
      (T.boundary.get ⟨j, hj⟩)) U = ⊤ := by
    rw [restrict_strict_transform_id, hZU, hSome3]
    exact c.saturate_coordinate_self b
  exact not_mem_support_of_restrict_top2 _ U hres x hxU

theorem erase_take_identity_boundary_eq (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    ((BoundaryStepCompatibility.identityBlowupBoundary T j hj).eraseIdx j).take (T.boundary.length - 1) =
      T.boundary.eraseIdx j := by
  have hlist : (T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
        (strictTransformIdeal (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)) =
      T.boundary.map (fun D =>
        strictTransformIdeal (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) (D.comap (𝟙 T.scheme))) := by
    simp only [List.map_map, Function.comp_def]
  have key := eraseIdx_map_eq_of_fixed_elsewhere
    (fun D : T.scheme.IdealSheafData =>
      strictTransformIdeal (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) (D.comap (𝟙 T.scheme)))
    T.boundary j
    (fun i h hij => strict_transform_other_boundary_eq T hV j hj i h hij)
  have hlen : j < (T.boundary.map (fun D =>
      strictTransformIdeal (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)
        (D.comap (𝟙 T.scheme)))).length := by
    simpa using hj
  show ((((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
        (strictTransformIdeal (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))) ++
      [exceptionalIdeal (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)]).eraseIdx j).take
      (T.boundary.length - 1) = T.boundary.eraseIdx j
  rw [hlist, List.eraseIdx_append_of_lt_length hlen, key]
  exact List.take_left' (List.length_eraseIdx_of_lt hj)

theorem restricted_identity_boundary_snc (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (j : ℕ) (hj : j < T.boundary.length) :
    IsSimpleNormalCrossings ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2)
      ((((BoundaryStepCompatibility.identityBlowupBoundary T j hj).eraseIdx j).take (T.boundary.length - 1)).map
        fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  rw [erase_take_identity_boundary_eq T hV j hj]
  exact snc_on_component_of_getElem_eq T.structureMap2 T.boundary hV.hChart8 j hj
    (T.boundary.get ⟨j, hj⟩) rfl

end IdentityBlowupBoundaryGeometry

end SchemeGeometry

end
