/- Reading edition
Proves compatibility of boundary erasure with field extension under prefix agreement and
establishes the component support condition for standard resolution problems.
-/

import Mathlib
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryStepFieldBaseChange
import R.AdditionalResults.B.BoundaryStepBaseChangeCompatibility
import R.AdditionalResults.B.BoundaryComponentIdealBasics
import R.AdditionalResults.B.BoundaryRestrictionDimensionDescent
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

namespace BoundaryStepCompatibility

private theorem boundary_equiv_erase_comap_of_take_eq {X Y : Scheme.{u}} (p : Y ⟶ X)
    (B : List X.IdealSheafData) (E' : List Y.IdealSheafData) (j : ℕ)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (List.map (fun D => D.comap p) B) E')
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (List.map (fun D => D.comap p) B))
    (hj : j < B.length) (hIndexLt7 : j < E'.length) :
    ResolutionProblem.BoundaryEquiv (List.take (E'.length - 1) (E'.eraseIdx j))
      (List.map (fun D => D.comap p) (List.take (B.length - 1) (B.eraseIdx j))) := by
  have e1 : List.take (E'.length - 1) (E'.eraseIdx j) = E'.eraseIdx j :=
    List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt hIndexLt7))
  have e2 : List.take (B.length - 1) (B.eraseIdx j) = B.eraseIdx j :=
    List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt hj))
  rw [e1, e2, ← List.eraseIdx_map]
  exact hBoundaryEquiv.symm.erase_idx_of_take_eq j hTakeEq2

private theorem is_closed_set_of_connected_component_subset {X : Type u} [TopologicalSpace X]
    (hOpenComponent : ∀ x : X, IsOpen (connectedComponent x)) (P : Set X) :
    IsClosed {x : X | connectedComponent x ⊆ P} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨connectedComponent x, ?_, hOpenComponent x, mem_connectedComponent⟩
  intro y hy
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx ⊢
  intro hsub
  refine hx ?_
  rw [connectedComponent_eq hy]
  exact hsub

theorem identity_boundary_erase_base_change (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange2 K f).scheme.IdealSheafData)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (T.baseChange2 K f).boundary E')
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.baseChange2 K f).boundary)
    (hIndexLt7 : j < E'.length) :
    ResolutionProblem.BoundaryEquiv
      (List.take (E'.length - 1)
        ((identityPullbackBoundary ((T.baseChange2 K f).withBoundary E')).eraseIdx j))
      (List.map (fun D => D.comap (fieldBaseChangeProjection T K f))
        (List.take (T.boundary.length - 1) ((identityPullbackBoundary T).eraseIdx j))) := by
  rw [identity_pullback_boundary_eq ((T.baseChange2 K f).withBoundary E'), identity_pullback_boundary_eq T]
  exact boundary_equiv_erase_comap_of_take_eq (fieldBaseChangeProjection T K f) T.boundary E' j hBoundaryEquiv hTakeEq2 hj hIndexLt7

theorem component_support_matches_of_standard (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) : componentSupportMatches T j hj := by
  intro h
  have := hV.is_noetherian
  have := SchemeGeometry.noetherian_space_subscheme (T.boundary.get ⟨j, hj⟩)
  have hSubschemeNoetherian2 : TopologicalSpace.NoetherianSpace
      ↥((orderLocusComponentOpens T j hj h).toScheme) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace ↥(orderLocusComponentSet T j hj))
  have hqc : AlgebraicGeometry.QuasiCompact
      ((orderLocusComponentOpens T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) := by
    constructor
    intro V _ _
    exact TopologicalSpace.NoetherianSpace.isCompact _
  have hclosed : IsClosed (orderLocusComponentSet T j hj) :=
    is_closed_set_of_connected_component_subset
      (fun x => is_open_connected_component _ x) _
  have hinj : Function.Injective ⇑(T.boundary.get ⟨j, hj⟩).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι).injective
  have hImageClosed : IsClosed (⇑(T.boundary.get ⟨j, hj⟩).subschemeι '' orderLocusComponentSet T j hj) :=
    (Scheme.Hom.isClosedEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι).isClosedMap _ hclosed
  have hU : Set.range ⇑(orderLocusComponentOpens T j hj h).ι = orderLocusComponentSet T j hj :=
    Scheme.Opens.range_ι _
  have hcomp : ⇑((orderLocusComponentOpens T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
      = ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ∘ ⇑(orderLocusComponentOpens T j hj h).ι := by
    funext x
    simp
  have hrange :
      Set.range ⇑((orderLocusComponentOpens T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
        = ⇑(T.boundary.get ⟨j, hj⟩).subschemeι '' orderLocusComponentSet T j hj := by
    rw [hcomp, Set.range_comp, hU]
  have hsupp : ((AlgebraicGeometry.Scheme.Hom.ker
        ((orderLocusComponentOpens T j hj h).ι ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι)).support : Set ↥T.scheme)
      = closure (Set.range
          ⇑((orderLocusComponentOpens T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
  rw [hsupp, hrange, hImageClosed.closure_eq]
  exact Set.preimage_image_eq _ hinj

end BoundaryStepCompatibility

end SchemeGeometry
