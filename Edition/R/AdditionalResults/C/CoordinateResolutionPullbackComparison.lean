/- Reading edition
Combines boundary prefix and index shift compatibility with coordinate cover hypotheses to
compare resolutions of a problem and its reduced pullback.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.A.AdaptedHypersurfaceComparisonHypotheses
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.B.BoundarySeparationInduction
import R.AdditionalResults.C.CoefficientCoverBoundarySeparation
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoordinateCoverResolutionDescentPart2
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.C.CoordinateResolutionSmoothPullback
import R.AdditionalResults.P.PartialBoundaryResolutionPullback
import R.AdditionalResults.F.FinalHypersurfaceAuxiliaryPullback
import R.AdditionalResults.B.BoundaryReindexingUnderBaseChange
import R.AdditionalResults.A.AdaptedHypersurfacesAlongBlowups
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace CoordinateCoverStage

theorem coordinate_pullback_same_ambient
    (hCoverCenter : _root_.SchemeGeometry.CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (limitAlg2 : ResolutionAlgorithm.{u})
    (hspec : ∀ i : ℕ, BoundaryPrefixCompatibility P i (A i) limitAlg2)
    (hshift : BoundaryIndexShiftCompatibility P A)
    (T : ResolutionProblem.{u}) (hBase73 : P T.dim)
    (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hDimMono2 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structureMap2],
      IsAdaptedHypersurface S.base S.structureMap2 S.ideal S.mult H)
    (hHCompat : IsSimpleNormalCrossings S.structureMap2 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV' : (BoundaryPullbackComparison.reducedPullbackProblem S q).Valid3)
    (hDimLe17 : (BoundaryPullbackComparison.reducedPullbackProblem S q).dim ≤ T.dim)
    (hBaseChange20 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2],
      IsAdaptedHypersurface (BoundaryPullbackComparison.reducedPullbackProblem S q).base
        (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2 (BoundaryPullbackComparison.reducedPullbackProblem S q).ideal
        (BoundaryPullbackComparison.reducedPullbackProblem S q).mult (H.comap q))
    (hPullbackHyp : IsSimpleNormalCrossings (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2 [H.comap q]) :
    isPullbackAfterOmittingEmptyCenters q
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S₀ _ i => A i S₀)
        (BoundaryPullbackComparison.reducedPullbackProblem S q) (H.comap q)).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S₀ _ i => A i S₀) S H).toPrincipalization2.toBlowupSequence2 := by
  have hLenEq : BoundaryPullbackComparison.survivingPrefixLength S q S.boundary.length
      = (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length := BoundaryPullbackComparison.surviving_prefix_length_full S q
  have hComparison := BoundaryPullbackComparison.partialBoundaryPullbackData P hmono A limitAlg2 hspec hshift hCoverCenter hinv T hBase73 S q hV hO
    hDimMono2 hV' hDimLe17 S.boundary.length le_rfl
  rw [hLenEq] at hComparison
  have hLftS : AlgebraicGeometry.LocallyOfFiniteType
      ((CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length).proj
        (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length).length ≫ S.structureMap2) :=
    BoundarySeparation.locally_of_finite_type_proj_comp hCoverCenter S hV _ _ le_rfl
  have hLftReduced : AlgebraicGeometry.LocallyOfFiniteType
      ((CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
          (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).proj
        (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
          (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).length
        ≫ (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2) :=
    BoundarySeparation.locally_of_finite_type_proj_comp hCoverCenter (BoundaryPullbackComparison.reducedPullbackProblem S q) hV' _ _
      le_rfl
  have hF := CoordinateResolutionPullback.separationInvariant_iterate hCoverCenter hinv P hmono A limitAlg2 hspec T hBase73 S
    hV hO hDimMono2 H hHCompat S.boundary.length le_rfl
  have hF' := CoordinateResolutionPullback.separationInvariant_iterate hCoverCenter hinv P hmono A limitAlg2 hspec T hBase73
    (BoundaryPullbackComparison.reducedPullbackProblem S q) hV' (CoordinateResolutionPullback.order_bound_smooth_pullback S q hV hO) hDimLe17 (H.comap q)
    hPullbackHyp (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length le_rfl
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hOrderLe : ∀ x : ↥(BoundaryPullbackComparison.reducedPullbackProblem S q).scheme,
      orderAt (BoundaryPullbackComparison.reducedPullbackProblem S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞) :=
    CoordinateResolutionPullback.order_bound_smooth_pullback S q hV hO
  have hDimLe : (CoordinateCoverResolutionEquations.auxiliaryProblem S
      (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length) hLftS
      [CoordinateCoverResolution.finalTransform (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length) H]
      S.boundary.length).dim ≤ T.dim :=
    hCoverCenter.auxiliary_problem_dim_le hV _ hLftS _ _ hDimMono2
  have hPAux : P (CoordinateCoverResolutionEquations.auxiliaryProblem S
      (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length) hLftS
      [CoordinateCoverResolution.finalTransform (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length) H]
      S.boundary.length).dim := hmono _ _ hDimLe hBase73
  have hProjectionCondition : IsSimpleNormalCrossings
      ((CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length).proj
        (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length).length ≫ S.structureMap2)
      ([CoordinateCoverResolution.finalTransform (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length) H] ++
        List.drop S.boundary.length
          ((CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length).boundary
            (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length).length)) := by
    simpa [CoordinateCoverResolution.finalTransform_eq_transformAt] using
      snc_transform_with_new_boundary hCoverCenter S hV hO H (@hH hV.locallyOfFiniteType)
        (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length) hF.2.2 _ le_rfl
  have hVU := BoundarySeparation.auxiliary_problem_standard hCoverCenter S hV
    (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length) hLftS
    [CoordinateCoverResolution.finalTransform (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length) H]
    S.boundary.length hProjectionCondition
  have hAuxReduced : (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q)
      (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length) hLftReduced
      [CoordinateCoverResolution.finalTransform (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length) (H.comap q)]
      (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).dim ≤ T.dim :=
    hCoverCenter.auxiliary_problem_dim_le hV' _ hLftReduced _ _ hDimLe17
  have hPAuxReduced : P (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q)
      (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length) hLftReduced
      [CoordinateCoverResolution.finalTransform (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length) (H.comap q)]
      (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).dim := hmono _ _ hAuxReduced hBase73
  have hRestrictedProjection : IsSimpleNormalCrossings
      ((CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).proj
        (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
          (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).length
        ≫ (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2)
      ([CoordinateCoverResolution.finalTransform (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
          (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length) (H.comap q)] ++
        List.drop (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length
          ((CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
            (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).boundary
            (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
              (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).length)) := by
    simpa [CoordinateCoverResolution.finalTransform_eq_transformAt] using
      snc_transform_with_new_boundary hCoverCenter (BoundaryPullbackComparison.reducedPullbackProblem S q) hV'
        (CoordinateResolutionPullback.order_bound_smooth_pullback S q hV hO) (H.comap q) (@hBaseChange20 hV'.locallyOfFiniteType)
        (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
          (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length) hF'.2.2 _ le_rfl
  have hVU' := BoundarySeparation.auxiliary_problem_standard hCoverCenter (BoundaryPullbackComparison.reducedPullbackProblem S q) hV'
    (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
      (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length) hLftReduced
    [CoordinateCoverResolution.finalTransform (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
      (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length) (H.comap q)]
    (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length hRestrictedProjection
  have hsep : BoundarySeparation.OrderLocusAvoidsBoundary S
      (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length) S.boundary.length := hF.1
  have hReducedProp : BoundarySeparation.OrderLocusAvoidsBoundary (BoundaryPullbackComparison.reducedPullbackProblem S q)
      (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length)
      (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length := hF'.1
  simp only [CoordinateCoverResolutionEquations.resolve_with_coordinate_ideal_eq]
  exact FinalTransformPullback.exists_auxiliary_pullback_comparison (P := P) (A := A) (limitAlg2 := limitAlg2) (S := S) (q := q)
    (s := CoordinateResolutionPullback.partialBoundaryResolution hinv T A S S.boundary.length)
    (s' := CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
      (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length)
    (Datum2 := hComparison) (hLftS := hLftS) (hLftReduced := hLftReduced) (hinv := hinv) (T := T) (hCoverCenter := hCoverCenter)
    (hspec := hspec 0) (H := H) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (hOrderLe := hOrderLe)
    (hDimLe := hDimLe) (hPAux := hPAux) (hVU := hVU) (hAuxReduced := hAuxReduced) (hPAuxReduced := hPAuxReduced) (hVU' := hVU')
    (hsep := hsep) (hReducedProp := hReducedProp)

theorem indexed_coordinate_pullback
    (hCoverCenter : _root_.SchemeGeometry.CoverCenterHypotheses.{u})
    (hInvariantAx : _root_.SchemeGeometry.AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses)
    (hContainment4 : _root_.SchemeGeometry.CoordinateResolutionPullback.CoefficientPenultimateContainment.{u})
    (hSmoothPullback2 : _root_.SchemeGeometry.CoordinateResolutionPullback.CoordinateIdealSmoothPullback.{u})
    (hinv : IsoTransportAxioms.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (limitAlg2 : ResolutionAlgorithm.{u})
    (hspec : ∀ i : ℕ, BoundaryPrefixCompatibility P i (A i) limitAlg2)
    (hshift : BoundaryIndexShiftCompatibility P A)
    (T T' : ResolutionProblem.{u}) (hBase73 : P T.dim) (hPDimT2 : P T'.dim)
    (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hDimMono2 : S.dim ≤ T.dim)
    (hBoundaryNeTop : ∀ D ∈ S.boundary, D ≠ ⊤)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structureMap2],
      IsAdaptedHypersurface S.base S.structureMap2 S.ideal S.mult H)
    (hHCompat : IsSimpleNormalCrossings S.structureMap2 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV' : (BoundaryPullbackComparison.reducedPullbackProblem S q).Valid3)
    (hDimLe17 : (BoundaryPullbackComparison.reducedPullbackProblem S q).dim ≤ T'.dim)
    (hBaseChange20 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2],
      IsAdaptedHypersurface (BoundaryPullbackComparison.reducedPullbackProblem S q).base
        (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2 (BoundaryPullbackComparison.reducedPullbackProblem S q).ideal
        (BoundaryPullbackComparison.reducedPullbackProblem S q).mult (H.comap q))
    (hPullbackHyp : IsSimpleNormalCrossings (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2 [H.comap q]) :
    isPullbackAfterOmittingEmptyCenters q
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T' (indexedRecursiveResolutions A T')
        (BoundaryPullbackComparison.reducedPullbackProblem S q) (H.comap q)).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (indexedRecursiveResolutions A T) S H).toPrincipalization2.toBlowupSequence2 := by
  rcases le_total T.dim T'.dim with hle | hle
  · rw [resolve_coordinate_eq_of_dim_le hCoverCenter hinv A T T' hle S hV hDimMono2 H]
    exact coordinate_pullback_same_ambient hCoverCenter hinv P hmono A limitAlg2 hspec hshift T' hPDimT2 S hV hO
      (le_trans hDimMono2 hle) H hH hHCompat q hV' hDimLe17 hBaseChange20 hPullbackHyp
  · rw [resolve_coordinate_eq_of_dim_le hCoverCenter hinv A T' T hle (BoundaryPullbackComparison.reducedPullbackProblem S q) hV' hDimLe17
      (H.comap q)]
    exact coordinate_pullback_same_ambient hCoverCenter hinv P hmono A limitAlg2 hspec hshift T hBase73 S hV hO hDimMono2
      H hH hHCompat q hV' (le_trans hDimLe17 hle) hBaseChange20 hPullbackHyp

end CoordinateCoverStage

end SchemeGeometry

end
