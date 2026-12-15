/- Reading edition
Combines cover and descent hypotheses with lower-dimensional tower compatibility to show
the coordinate cover algorithm satisfies bounded order tower compatibility, including the
dimension at most n case.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.CoordinateCoverCenterConditionDescent
import R.AdditionalResults.C.CoordinateCoverResolutionDescent
import R.AdditionalResults.C.CoordinateCoverStageClosedImmersion
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

namespace CoordinateCoverStage

theorem bounded_order_tower_compat_of_cover
    (hinv : IsoTransportAxioms.{u}) (P Q : ℕ → Prop) (A : ℕ → ResolutionAlgorithm.{u})
    (L L' : ResolutionAlgorithm.{u})
    (hDescend : ∀ a b : ℕ, a < b → P b → Q a)
    (hCompat64 : TowerCompatibility Q L L')
    (hIdx8 : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) L)
    (hCoverCenter : CoverCenterHypotheses hinv P A)
    (hShift16 : CoverDescentHypotheses hinv P A L) :
    BoundedOrderTowerCompatibility P (coordinateCoverAlgorithm hinv A) L := by
  refine
    { cert := ?_, base_change := ?_, fieldExtension := ?_, pushforward := ?_,
      order_le := ?_, center_nonempty := ?_, output_satisfies_requirement := ?_, smoothPullback := ?_,
      dimStep := ?_, invariance := ?_ }
  · intro T hWitness hdim hO i hi
    exact coordinate_cover_auxiliary_center hinv P A L hCoverCenter hShift16 T hWitness hdim
      ((ResolutionProblem.order_bounded_by_mult_iff T).mp hO) i hi
  · intro T hWitness hdim hO K _ _ f E' hBoundaryEquiv hV' hP' hOrderBound11
    have hOrderLe9 : ∀ x : ↥((T.baseChange2 K f).withBoundary E').scheme,
        orderAt ((T.baseChange2 K f).withBoundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (ResolutionProblem.order_bounded_by_mult_iff ((T.baseChange2 K f).withBoundary E')).mp hOrderBound11 x
      rwa [ResolutionProblem.with_boundary_mult, ResolutionProblem.base_change_mult] at h
    exact hShift16.base_change T hWitness hdim ((ResolutionProblem.order_bounded_by_mult_iff T).mp hO) K f E' hBoundaryEquiv hV'
      hP' hOrderLe9
  · intro T hWitness hdim hO K _ _ f E' hBoundaryEquiv hV' hP' hOrderBound11
    have hOrderLe9 : ∀ x : ↥((T.baseChange2 K f).withBoundary E').scheme,
        orderAt ((T.baseChange2 K f).withBoundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (ResolutionProblem.order_bounded_by_mult_iff ((T.baseChange2 K f).withBoundary E')).mp hOrderBound11 x
      rwa [ResolutionProblem.with_boundary_mult, ResolutionProblem.base_change_mult] at h
    exact hShift16.fieldExtension T hWitness hdim ((ResolutionProblem.order_bounded_by_mult_iff T).mp hO) K f E' hBoundaryEquiv
      hV' hP' hOrderLe9
  · intro T hWitness hdim hO hBoundaryEq hMult Y q e _ hq hResolution J hPosVal hJAux hJi
    exact coordinateCoverAlgorithm_pushforward_of_closedImmersion hinv P Q A L L' hCoverCenter hShift16 hIdx8 hCompat64 hDescend T hWitness hdim hO
      hBoundaryEq hMult Y q e hq hResolution J hPosVal hJAux hJi
  · intro T hWitness hdim hO i hi x
    exact coordinate_cover_order_at_le_mult hinv P A L hShift16 T hWitness hdim ((ResolutionProblem.order_bounded_by_mult_iff T).mp hO) i hi x
  · intro T hWitness hdim hO i hi
    exact cover_center_support_nonempty hinv P A L hCoverCenter hShift16 T hWitness hdim
      ((ResolutionProblem.order_bounded_by_mult_iff T).mp hO) i hi
  · intro T hWitness hdim hO
    exact coordinate_cover_resolves hinv P A L hCoverCenter hShift16 T hWitness hdim
      ((ResolutionProblem.order_bounded_by_mult_iff T).mp hO)
  · intro T hWitness hdim hO Y q g _ hq E' hBoundaryEquiv hV' hP' hOrderBound11
    have hMult : ((T.pullbackAlong Y q g).withBoundary E').mult = T.mult :=
      (ResolutionProblem.with_boundary_mult (T.pullbackAlong Y q g) E').trans
        (T.pullback_along_mult Y q g)
    have hOrderLe9 : ∀ x : ↥((T.pullbackAlong Y q g).withBoundary E').scheme,
        orderAt ((T.pullbackAlong Y q g).withBoundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (ResolutionProblem.order_bounded_by_mult_iff ((T.pullbackAlong Y q g).withBoundary E')).mp hOrderBound11 x
      rwa [hMult] at h
    exact hShift16.smoothPullback T hWitness hdim ((ResolutionProblem.order_bounded_by_mult_iff T).mp hO) Y q g hq E' hBoundaryEquiv
      hV' hP' hOrderLe9
  · intro T hWitness hdim hO Y q g _ _ hq E' hBoundaryEquiv hV' hP' hOrderBound11
    have hMult : ((T.pullbackAlong Y q g).withBoundary E').mult = T.mult :=
      (ResolutionProblem.with_boundary_mult (T.pullbackAlong Y q g) E').trans
        (T.pullback_along_mult Y q g)
    have hOrderLe9 : ∀ x : ↥((T.pullbackAlong Y q g).withBoundary E').scheme,
        orderAt ((T.pullbackAlong Y q g).withBoundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (ResolutionProblem.order_bounded_by_mult_iff ((T.pullbackAlong Y q g).withBoundary E')).mp hOrderBound11 x
      rwa [hMult] at h
    exact hShift16.dimStep T hWitness hdim ((ResolutionProblem.order_bounded_by_mult_iff T).mp hO) Y q g hq
      E' hBoundaryEquiv hV' hP' hOrderLe9
  · intro T hWitness hdim hO hemp
    exact cover_length_zero_of_empty_order_locus hinv P A T hWitness hdim
      ((ResolutionProblem.order_bounded_by_mult_iff T).mp hO) hemp

theorem bounded_order_tower_compat_le
    (hinv : IsoTransportAxioms.{u}) (n : ℕ) (A : ℕ → ResolutionAlgorithm.{u})
    (L L' : ResolutionAlgorithm.{u})
    (hCompat64 : TowerCompatibility (fun d => d < n) L L')
    (hIdx8 : ∀ j : ℕ, BoundaryPrefixCompatibility (fun d => d ≤ n) j (A j) L)
    (hCoverCenter : CoverCenterHypotheses hinv (fun d => d ≤ n) A)
    (hShift16 : CoverDescentHypotheses hinv (fun d => d ≤ n) A L) :
    BoundedOrderTowerCompatibility (fun d => d ≤ n) (coordinateCoverAlgorithm hinv A) L :=
  bounded_order_tower_compat_of_cover hinv (fun d => d ≤ n) (fun d => d < n) A L L'
    (fun _ _ hab hb => lt_of_lt_of_le hab hb) hCompat64 hIdx8 hCoverCenter hShift16

end CoordinateCoverStage

end SchemeGeometry
