/- Reading edition
Shows that field extension preserves the identity pullback ideal and, under boundary
compatibility and matching prefix assumptions, the selected boundary component ideal.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryStepFieldBaseChange
import R.AdditionalResults.B.BoundaryStepBaseChangeCompatibility
import R.AdditionalResults.S.SmoothBoundaryComponentPullback
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

theorem valid_of_with_boundary_of_boundary_equiv
    (hStandardTransfer : ∀ (S : ResolutionProblem.{u}) (F : List S.scheme.IdealSheafData), S.Valid3 →
      ResolutionProblem.BoundaryEquiv S.boundary F → (S.withBoundary F).Valid3)
    (T : ResolutionProblem.{u}) (E' : List T.scheme.IdealSheafData)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv T.boundary E')
    (hV : (T.withBoundary E').Valid3) : T.Valid3 := by
  have hBoundaryRelSymm : ResolutionProblem.BoundaryEquiv (T.withBoundary E').boundary T.boundary := hBoundaryEquiv.symm
  have h := hStandardTransfer (T.withBoundary E') T.boundary hV hBoundaryRelSymm
  have he : (T.withBoundary E').withBoundary T.boundary = T := ResolutionProblem.with_boundary_self T
  rwa [he] at h

private theorem boundary_component_eq_of_get_eq2 (S : ResolutionProblem.{u})
    (E' : List S.scheme.IdealSheafData) (j : ℕ) (hIndexLt7 : j < E'.length)
    (hj : j < S.boundary.length)
    (hGetEq2 : E'.get ⟨j, hIndexLt7⟩ = S.boundary.get ⟨j, hj⟩) :
    BoundaryStepCompatibility.boundaryComponentIdeal (S.withBoundary E') j hIndexLt7 = BoundaryStepCompatibility.boundaryComponentIdeal S j hj := by
  rw [BoundaryStepCompatibility.boundary_ideal_eq_component_locus (S.withBoundary E') j hIndexLt7,
    BoundaryStepCompatibility.boundary_ideal_eq_component_locus S j hj]
  exact congrArg (fun D => BoundaryStepCompatibility.componentLocusIdeal S.ideal S.mult D) hGetEq2

private theorem identity_pullback_ideal_eq (S : ResolutionProblem.{u}) :
    BoundaryStepCompatibility.identityPullbackIdeal S = S.ideal := by
  unfold BoundaryStepCompatibility.identityPullbackIdeal
  simp [Scheme.IdealSheafData.comap_id]

theorem boundary_component_field_base_change
    {hres : BlowupRestrictionProperty.{u}} {hno : BlowupPreservesNoetherian.{u}}
    (hAlgorithm : BoundaryLiftCompatibility hres hno)
    (hStandardTransfer : ∀ (S : ResolutionProblem.{u}) (F : List S.scheme.IdealSheafData), S.Valid3 →
      ResolutionProblem.BoundaryEquiv S.boundary F → (S.withBoundary F).Valid3) :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
        (E' : List (T.baseChange2 K f).scheme.IdealSheafData),
        ResolutionProblem.BoundaryEquiv (T.baseChange2 K f).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (hIndexLt7 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.baseChange2 K f).boundary →
          ((T.baseChange2 K f).withBoundary E').Valid3 →
            BoundaryStepCompatibility.boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7 =
              (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).comap (fieldBaseChangeProjection T K f) := by
  intro T hV K iK instFieldExt f E' hBoundaryEquiv j hj hIndexLt7 hDivisor hV'
  have hBaseChangeStandard : (T.baseChange2 K f).Valid3 :=
    valid_of_with_boundary_of_boundary_equiv hStandardTransfer (T.baseChange2 K f) E' hBoundaryEquiv hV'
  have hj' : j < (T.baseChange2 K f).boundary.length := by
    have h := congrArg List.length hDivisor
    rw [List.length_take, List.length_take] at h
    omega
  have hGetEq2 : E'.get ⟨j, hIndexLt7⟩ = (T.baseChange2 K f).boundary.get ⟨j, hj'⟩ :=
    get_eq_of_take_succ_eq E' (T.baseChange2 K f).boundary j hDivisor hIndexLt7 hj'
  rw [boundary_component_eq_of_get_eq2 (T.baseChange2 K f) E' j hIndexLt7 hj' hGetEq2]
  exact hAlgorithm.baseChangeCompatibility T hV K f hBaseChangeStandard j hj hj'

theorem identity_ideal_field_base_change :
    ∀ (T : ResolutionProblem.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.baseChange2 K f).scheme.IdealSheafData),
      BoundaryStepCompatibility.identityPullbackIdeal ((T.baseChange2 K f).withBoundary E') =
        (BoundaryStepCompatibility.identityPullbackIdeal T).comap (fieldBaseChangeProjection T K f) := by
  intro T K iK instFieldExt f E'
  rw [identity_pullback_ideal_eq, identity_pullback_ideal_eq, ResolutionProblem.with_boundary_ideal]
  exact ResolutionProblem.base_change_ideal T K f

end SchemeGeometry
