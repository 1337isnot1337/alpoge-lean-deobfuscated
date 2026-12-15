/- Reading edition
Decomposes coordinate ideals into finite suprema of singleton ideals and establishes order
one for standard boundary components and smoothness of their intersections.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateBlowupChartIdealTransforms
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.J.JacobianCoordinateIdealOrder
import R.AdditionalResults.G.GenericOrderAlongCoordinateDivisors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace StandardBoundaryProperties

theorem comap_finset_iSup {X Y : Scheme.{u}} {ι : Type v} (f : X ⟶ Y)
    (I : ι → Y.IdealSheafData) (S : Finset ι) :
    (⨆ j ∈ S, I j).comap f = ⨆ j ∈ S, (I j).comap f := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.iSup_insert, Finset.iSup_insert, Scheme.IdealSheafData.comap_sup, ih]

theorem restrict_ideal_finset_iSup {X : Scheme.{u}} {ι : Type v} (U : X.Opens)
    (I : ι → X.IdealSheafData) (S : Finset ι) :
    restrictIdeal2 (⨆ j ∈ S, I j) U = ⨆ j ∈ S, restrictIdeal2 (I j) U :=
  comap_finset_iSup U.ι I S

private theorem of_ideal_top_sup {X : Scheme.{u}} [IsAffine X] (I J : Ideal Γ(X, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop (I ⊔ J) =
      Scheme.IdealSheafData.ofIdealTop I ⊔ Scheme.IdealSheafData.ofIdealTop J := by
  ext U : 2
  simp [Scheme.IdealSheafData.ofIdealTop, Ideal.map_sup]

theorem coordinate_subspace_ideal_insert (k : Type u) [Field k] (m : ℕ) (j : Fin m)
    (S : Finset (Fin m)) :
    coordinateSubspaceIdeal k m (insert j S) =
      coordinateSubspaceIdeal k m {j} ⊔ coordinateSubspaceIdeal k m S := by
  classical
  rw [coordinate_subspace_ideal_eq, coordinate_subspace_ideal_eq, coordinate_subspace_ideal_eq,
    Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Finset.coe_singleton,
    Set.image_singleton, of_ideal_top_sup]

theorem coordinate_subspace_ideal_eq_iSup (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    coordinateSubspaceIdeal k m S = ⨆ j ∈ S, coordinateSubspaceIdeal k m {j} := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [coordinate_subspace_ideal_empty]
  · intro a s _ ih
    rw [coordinate_subspace_ideal_insert, ih, Finset.iSup_insert]

theorem coordinate_ideal_eq_iSup {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (m : ℕ) (c : EtaleCoordinateChart p U m)
    (S : Finset (Fin m)) :
    c.coordinateIdeal S = ⨆ j ∈ S, c.coordinateIdeal {j} := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, coordinate_subspace_ideal_eq_iSup, comap_finset_iSup]
  exact iSup_congr fun j => iSup_congr fun _ => (c.coordinate_ideal_eq_comap {j}).symm

theorem boundary_order_eq_one : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ D ∈ T.boundary, ∀ x : ↥T.scheme, x ∈ D.support → orderAt D x = 1 := by
  intro T hT D hD x hx
  have : AlgebraicGeometry.Smooth T.structureMap2 := hT.smooth
  obtain ⟨_, hpos⟩ := (simple_normal_crossings_iff T.structureMap2 T.boundary).1 hT.hChart8
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := (hpos x).exists_adapted_coordinates
  obtain ⟨i, hi, hGetEq⟩ := List.mem_iff_getElem.1 hD
  cases hai : a i with
  | none =>
      refine absurd hx (not_mem_support_of_restrict_top2 D U ?_ x hxU)
      rw [← hGetEq]
      exact hnone i hi hai
  | some t =>
      obtain ⟨V, m', hxV, hVU', hV, -⟩ := exists_affine_jacobian_chart_inside T.structureMap2 x U hxU
      have hRestrictEq : restrictIdeal2 D U = c.coordinateIdeal {t} := by
        rw [← hGetEq]
        exact hsome i hi t hai
      have hRestrictVEq : restrictIdeal2 D V = (c.restrict2 hVU').coordinateIdeal {t} :=
        restrict_coordinate_ideal_of_le hVU' c D {t} hRestrictEq
      exact singleton_coord_order_eq_one T.structureMap2 hV
        (c.restrict2 hVU') t D hRestrictVEq x hxV hx

theorem boundary_intersection_smooth : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ J : Finset (Fin T.boundary.length),
      AlgebraicGeometry.Smooth ((boundaryIntersectionIdeal T.boundary J).subschemeι ≫ T.structureMap2) := by
  classical
  intro T hT J
  refine smooth_of_locally_coordinate_ideal (p := T.structureMap2) (boundaryIntersectionIdeal T.boundary J) ?_
  intro x hx
  obtain ⟨_, hpos⟩ := (simple_normal_crossings_iff T.structureMap2 T.boundary).1 hT.hChart8
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := (hpos x).exists_adapted_coordinates
  have hle : ∀ j ∈ J, T.boundary.get j ≤ boundaryIntersectionIdeal T.boundary J := by
    intro j hj
    rw [boundary_intersection_ideal_eq]
    exact le_iSup₂ (f := fun j (_ : j ∈ J) => T.boundary.get j) j hj
  have hxj : ∀ j ∈ J, x ∈ (T.boundary.get j).support := by
    intro j hj
    rw [mem_support_iff_stalk_ne_top]
    intro hcon
    have h2 := stalk_ideal_mono (hle j hj) x
    rw [hcon] at h2
    exact (mem_support_iff_stalk_ne_top _ _).1 hx (top_le_iff.1 h2)
  have hJSomeCoord : ∀ j ∈ J, ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    cases haj : a (j : ℕ) with
    | none =>
        refine absurd (hxj j hj)
          (not_mem_support_of_restrict_top2 _ U ?_ x hxU)
        rw [List.get_eq_getElem]
        exact hnone (j : ℕ) j.isLt haj
    | some t => exact ⟨t, rfl⟩
  refine ⟨U, hxU, m, c, J.biUnion (fun j => (a (j : ℕ)).toFinset), ?_⟩
  have h1 : restrictIdeal2 (boundaryIntersectionIdeal T.boundary J) U
      = ⨆ j ∈ J, restrictIdeal2 (T.boundary.get j) U := by
    rw [boundary_intersection_ideal_eq]
    exact restrict_ideal_finset_iSup U (fun j => T.boundary.get j) J
  have h2 : c.coordinateIdeal (J.biUnion (fun j => (a (j : ℕ)).toFinset))
      = ⨆ t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset), c.coordinateIdeal {t} :=
    coordinate_ideal_eq_iSup T.structureMap2 U m c _
  rw [h1, h2]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j => iSup_le fun hj => ?_
    obtain ⟨t, ht⟩ := hJSomeCoord j hj
    have hres : restrictIdeal2 (T.boundary.get j) U = c.coordinateIdeal {t} := by
      rw [List.get_eq_getElem]
      exact hsome (j : ℕ) j.isLt t ht
    have htS : t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset) :=
      Finset.mem_biUnion.2 ⟨j, hj, by simp [ht]⟩
    rw [hres]
    exact le_iSup₂
      (f := fun t (_ : t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset)) =>
        c.coordinateIdeal ({t} : Finset (Fin m))) t htS
  · refine iSup_le fun t => iSup_le fun htS => ?_
    obtain ⟨j, hj, htMemA⟩ := Finset.mem_biUnion.1 htS
    have ht : a (j : ℕ) = some t := Option.mem_def.1 (Option.mem_toFinset.1 htMemA)
    have hres : restrictIdeal2 (T.boundary.get j) U = c.coordinateIdeal {t} := by
      rw [List.get_eq_getElem]
      exact hsome (j : ℕ) j.isLt t ht
    rw [← hres]
    exact le_iSup₂ (f := fun j (_ : j ∈ J) => restrictIdeal2 (T.boundary.get j) U) j hj

end StandardBoundaryProperties

end SchemeGeometry

end
